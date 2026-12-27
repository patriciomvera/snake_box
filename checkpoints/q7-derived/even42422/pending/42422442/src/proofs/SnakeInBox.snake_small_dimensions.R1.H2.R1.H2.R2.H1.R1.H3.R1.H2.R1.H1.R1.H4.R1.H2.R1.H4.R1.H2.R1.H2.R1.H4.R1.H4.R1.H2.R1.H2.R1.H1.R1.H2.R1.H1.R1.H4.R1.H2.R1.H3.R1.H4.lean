import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s34027 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277113) (lf 8781587009179482718228) (lf 57349)) (node (lf 794689) (lf 14362001475) (lf 794689) (lf 794689)) (node (lf 614467) (lf 8265105209906579554348) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 1062940781927301158) (lf 1990851) (lf 1990851))) (node (node (lf 4899151881) (lf 3375481) (lf 7674674287159932289060) (lf 4899151881)) (node (lf 130303739125925) (lf 8264952076524132401176) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772262603) (lf 112162266251316) (lf 15772262603) (lf 15772262603)) (node (lf 68726792478765) (lf 1130538762373087342) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14161191059) (lf 918841536836894748) (lf 8781713129760258621496) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 7527091322972686172188) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308438262509879316) (lf 123158724870216) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16443662547) (lf 1153029265873731592) (lf 16443662547) (lf 16443662547))) (node (node (lf 1253401) (lf 864790095440904244) (lf 9076870068527682142312) (lf 1253401)) (node (lf 1548467) (lf 8855256897381701435422) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 1098963530357309448) (lf 1728715) (lf 1728715)) (node (lf 141304224686305) (lf 1153003977508569102) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1335443) (lf 3211591) (lf 6789140491931134230550) (lf 1335443)) (node (lf 8412526040113556504708) (lf 1135023667417153620) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172896167502018) (lf 7527136368864564609070) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241445) (lf 1130512371275055172) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624270987) (lf 3408255) (lf 8560226089090658467876) (lf 13624270987)) (node (lf 11142328850567594852366) (lf 9298077831044803428376) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114912724082885) (lf 9298239976024551850036) (lf 114912724082885) (lf 114912724082885)) (node (lf 9298240007368016167116) (lf 1152999579059339272) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 117108525670547) (lf 878296495940796446) (lf 8707800059272789360708) (lf 117108525670547)) (node (lf 101717107957911) (lf 112160655638556) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426780905495) (lf 8855392030659290234956) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135041812513980596) (lf 1153049057083326472) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10268876937) (lf 12215148598) (lf 10268876937) (lf 10268876937)) (node (lf 4362575925) (lf 9298077834343338311710) (lf 4362575925) (lf 4362575925)) (node (lf 8389369885) (lf 1130538755796418572) (lf 8389369885) (lf 8389369885)) (node (lf 3416479) (lf 8707745986390446866446) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074084997) (lf 3473749) (lf 8560172038198548529174) (lf 11074084997)) (node (lf 1368201) (lf 8264843990133075312664) (lf 1368201) (lf 1368201)) (node (lf 57729259987013) (lf 117659421818926) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 1062958374113345606) (lf 6912794663) (lf 6912794663))) (node (node (lf 918820095354028164) (lf 878307490654584856) (lf 1153029267886997542) (lf 918820095354028164)) (node (lf 16174817455) (lf 7379409283991684235292) (lf 16174817455) (lf 16174817455)) (node (lf 8707854109071898132620) (lf 7896125297933001785398) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407344877742) (lf 7674521149379438624776) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1237015) (lf 954849988058832926) (lf 8707800060372300988486) (lf 1237015)) (node (lf 1515577) (lf 6715389548831227346974) (lf 1515577) (lf 1515577)) (node (lf 14430150857) (lf 9298167936022699835476) (lf 14430150857) (lf 14430150857)) (node (lf 135805122822326) (lf 7305649320498383061004) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 846763051944411276) (lf 963877535526600768) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16980091061) (lf 7822203208151649861676) (lf 16980091061) (lf 16980091061)) (node (lf 6376054815) (lf 1062934734143586324) (lf 6376054815) (lf 6376054815)) (node (lf 3277079) (lf 9076897040647423164430) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4764852231) (lf 3514795) (lf 9076861016248450646038) (lf 4764852231)) (node (lf 11611234443) (lf 7379472332187444281368) (lf 11611234443) (lf 11611234443)) (node (lf 14027399367) (lf 7896026217641687826484) (lf 14027399367) (lf 14027399367)) (node (lf 15638257865) (lf 1130533264412213352) (lf 15638257865) (lf 15638257865))) (node (node (lf 1006739465) (lf 1134996726496591896) (lf 8560172056890246201400) (lf 1006739465)) (node (lf 31339638579221) (lf 9297933718055750565916) (lf 31339638579221) (lf 31339638579221)) (node (lf 132506252353741) (lf 8855355995265201438784) (lf 132506252353741) (lf 132506252353741)) (node (lf 17248952559) (lf 7231952413996934955016) (lf 17248952559) (lf 17248952559))) (node (node (lf 100615582834823) (lf 900814488306475052) (lf 8781695128555888640080) (lf 100615582834823)) (node (lf 12416639129) (lf 9297942726354516951070) (lf 12416639129) (lf 12416639129)) (node (lf 761931) (lf 747682759421771784) (lf 761931) (lf 761931)) (node (lf 1711436585662906428) (lf 1153035863212032012) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 6509813789) (lf 1008916280780783688) (lf 6509813789) (lf 6509813789)) (node (lf 12953575599) (lf 8855301941074556616748) (lf 12953575599) (lf 12953575599)) (node (lf 843877) (lf 882795697320525860) (lf 843877) (lf 843877)) (node (lf 3309863) (lf 8707691946493453205524) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1106053) (lf 3506491) (lf 8707908119275567382548) (lf 1106053)) (node (lf 352291) (lf 15033983072) (lf 352291) (lf 352291)) (node (lf 1663171) (lf 9298239971626505338924) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 140754334040102) (lf 1876069) (lf 1876069))) (node (node (lf 13490004103) (lf 3539321) (lf 7305793448880598712356) (lf 13490004103)) (node (lf 15906218149) (lf 100065759117336) (lf 15906218149) (lf 15906218149)) (node (lf 1679437) (lf 116560312827956) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 140753864188020) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1220629) (lf 954848888547205148) (lf 9003083065844430651448) (lf 1220629)) (node (lf 9002857885867424645268) (lf 8264961085922410414108) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443416787) (lf 9298113886230101524552) (lf 16443416787) (lf 16443416787)) (node (lf 7852679221) (lf 8781541966586139164680) (lf 7852679221) (lf 7852679221))) (node (node (lf 1677910025) (lf 918833285130903604) (lf 1153056760107286632) (lf 1677910025)) (node (lf 1564851) (lf 105563719991326) (lf 1564851) (lf 1564851)) (node (lf 1663131) (lf 140746615382024) (lf 1663131) (lf 1663131)) (node (lf 141304157569248) (lf 7305649321597894688782) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 872488965) (lf 3375433) (lf 8560027923010472411158) (lf 872488965)) (node (lf 10847144912192639614982) (lf 1080987063388209219) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412670172895966150788) (lf 8855301942174068244526) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547845) (lf 1130531062973005892) (lf 16443547845) (lf 16443547845))) (node (node (lf 5167489035) (lf 3539327) (lf 9076734923155465437220) (lf 5167489035)) (node (lf 12819226791) (lf 131951596797976) (lf 12819226791) (lf 12819226791)) (node (lf 112713566560397) (lf 7822284278442500816950) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298226494919463764140) (lf 7305577260705321746440) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 99516071190661) (lf 810734798842003486) (lf 1153035866970128452) (lf 99516071190661)) (node (lf 100617327796375) (lf 8855355975473992138780) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038389123694614) (lf 9298167931624653324364) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023543) (lf 9076870015751124008968) (lf 2023543) (lf 2023543))) (node (node (lf 237595) (lf 1135014320695902262) (lf 237595) (lf 237595)) (node (lf 4094074925) (lf 131951999451166) (lf 4094074925) (lf 4094074925)) (node (lf 15101304989) (lf 1130531059349127182) (lf 15101304989) (lf 15101304989)) (node (lf 3383707) (lf 1153030365788028942) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221601413) (lf 3473751) (lf 8560181045397803286550) (lf 13221601413)) (node (lf 1515685) (lf 6420178589958019465240) (lf 1515685) (lf 1515685)) (node (lf 57729259986953) (lf 7896161322331974303790) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 1130538759688732742) (lf 15638257831) (lf 15638257831))) (node (node (lf 918828892453707908) (lf 918817891968114712) (lf 8781587019075087368230) (lf 918828892453707908)) (node (lf 1974465) (lf 7895918118056491204636) (lf 1974465) (lf 1974465)) (node (lf 53331750395977) (lf 123157516910646) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856913489) (lf 9076473698983914684424) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 47830836371475) (lf 963877533244899358) (lf 1153035867104346182) (lf 47830836371475)) (node (lf 35737953558553) (lf 7822194193255813709854) (lf 35737953558553) (lf 35737953558553)) (node (lf 14430052505) (lf 9298240000213807661152) (lf 14430052505) (lf 14430052505)) (node (lf 7986815033) (lf 9076536751577721241612) (lf 7986815033) (lf 7986815033))) (node (node (lf 8117414155484147122316) (lf 1080969474624847936) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564735) (lf 7527082324569524437036) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 140754333892628) (lf 14967038111) (lf 14967038111)) (node (lf 3490079) (lf 8559964871516177481748) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597689991) (lf 3178857) (lf 1153055655092715542) (lf 9597689991)) (node (lf 1417261) (lf 8855211858086892765208) (lf 1417261) (lf 1417261)) (node (lf 13490512009) (lf 7379562419573154644020) (lf 13490512009) (lf 13490512009)) (node (lf 1080992019110461640) (lf 140753058881640) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5435940873) (lf 711654507528044572) (lf 9076689898154307928120) (lf 5435940873)) (node (lf 64324987297813) (lf 8264925057125391384604) (lf 64324987297813) (lf 64324987297813)) (node (lf 131956429430988) (lf 123158187999296) (lf 131956429430988) (lf 131956429430988)) (node (lf 16175177961) (lf 8707691939896383438856) (lf 16175177961) (lf 16175177961))) (node (node (lf 118208171532435) (lf 963864884029186092) (lf 9003074071839315427408) (lf 118208171532435)) (node (lf 12953526425) (lf 7527082316872943042590) (lf 12953526425) (lf 12953526425)) (node (lf 778267) (lf 882790748243132424) (lf 778267) (lf 778267)) (node (lf 141304224719069) (lf 9003074034455920082956) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 532511) (lf 1135017070347386952) (lf 532511) (lf 532511)) (node (lf 12819226783) (lf 8265042159511796252716) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 1130531060825522212) (lf 1892581) (lf 1892581)) (node (lf 3440941) (lf 7305793440084505690132) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 1153049057888632852) (lf 1597573)) (node (lf 1466531) (lf 16912769148) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 8264952088618760306734) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 1130531062167699512) (lf 7047258149) (lf 7047258149))) (node (node (lf 13490135177) (lf 3391869) (lf 1153029267752779812) (lf 13490135177)) (node (lf 130303739076749) (lf 105563317338136) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 138550545711156) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639725) (lf 140754334695542) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 46732801155093) (lf 1008913529384468508) (lf 1153056756886061112) (lf 46732801155093)) (node (lf 65424767508519) (lf 105563585773596) (lf 65424767508519) (lf 65424767508519)) (node (lf 14832803989) (lf 9298239987019668127816) (lf 14832803989) (lf 14832803989)) (node (lf 7852564533) (lf 8560226073697495678984) (lf 7852564533) (lf 7852564533))) (node (node (lf 3825410069) (lf 963869282075697204) (lf 1153055660864077932) (lf 3825410069)) (node (lf 1466539) (lf 8855301933377975222302) (lf 1466539) (lf 1466539)) (node (lf 6510321741) (lf 1130484879725854732) (lf 6510321741) (lf 6510321741)) (node (lf 141303352131776) (lf 9076536752677232869390) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 1409392645) (lf 3391821) (lf 7305658333195195957270) (lf 1409392645)) (node (lf 12282290311) (lf 5829873772398985314328) (lf 12282290311) (lf 12282290311)) (node (lf 12027736550504384708614) (lf 8265042160611307880494) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892455) (lf 1107993270875504708) (lf 1892455) (lf 1892455))) (node (node (lf 42334217805837) (lf 711652308504789016) (lf 9076861023945032040484) (lf 42334217805837)) (node (lf 16040452239) (lf 8855446045267516456984) (lf 16040452239) (lf 16040452239)) (node (lf 114912724033677) (lf 9298023804341949300790) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449960495) (lf 8781316786604770230280) (lf 7449960495) (lf 7449960495))) (node (node (lf 117108525670533) (lf 864777994370547742) (lf 1153049061109858372) (lf 117108525670533)) (node (lf 135802505322663) (lf 123155772080156) (lf 135802505322663) (lf 135802505322663)) (node (lf 16577716439) (lf 138552693194836) (lf 16577716439) (lf 16577716439)) (node (lf 7986667575) (lf 6051171644292049518604) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269907) (lf 12886237248) (lf 1269907) (lf 1269907)) (node (lf 8389107757) (lf 8855392005370522796062) (lf 8389107757) (lf 8389107757)) (node (lf 16980353229) (lf 1130537656418992142) (lf 16980353229) (lf 16980353229)) (node (lf 3293449) (lf 9076734911060837531662) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7231862348606289805445) (lf 3440987) (lf 8707800033984021921814) (lf 7231862348606289805445)) (node (lf 1908921) (lf 86871619387416) (lf 1908921) (lf 1908921)) (node (lf 57729796874249) (lf 8265105211006091182126) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781959) (lf 1130531063778312272) (lf 16577781959) (lf 16577781959))) (node (node (lf 96217938911371) (lf 954846689523949592) (lf 8707908129171172032550) (lf 96217938911371)) (node (lf 12282405043) (lf 6420241642551826022428) (lf 12282405043) (lf 12282405043)) (node (lf 7583965261) (lf 8265105215404137693238) (lf 7583965261) (lf 7583965261)) (node (lf 1657386792662138960) (lf 7674584199774221926408) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 84023517438318590189256710) (lf 1080950779504255006) (lf 1153049061244076102) (lf 84023517438318590189256710)) (node (lf 3825639449) (lf 9297933719155262193694) (lf 3825639449) (lf 3825639449)) (node (lf 15101141145) (lf 698136016694919176) (lf 15101141145) (lf 15101141145)) (node (lf 206716105818168) (lf 9076626823570268815372) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 105014031999119) (lf 918844288233209928) (lf 105014031999119) (lf 105014031999119)) (node (lf 532543) (lf 9297969755648862617644) (lf 532543) (lf 532543)) (node (lf 15101321425) (lf 1130512368188047382) (lf 15101321425) (lf 15101321425)) (node (lf 3227941) (lf 7305649324896429572116) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134610055) (lf 3244397) (lf 7305658340891777351716) (lf 10134610055)) (node (lf 11068316684945203691532) (lf 95667712540696) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912455598217) (lf 8265006135112823734324) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960235) (lf 1099008061853302892) (lf 16040960235) (lf 16040960235))) (node (node (lf 663565) (lf 878296495806578716) (lf 8781587028970692018232) (lf 663565)) (node (lf 99517816152213) (lf 7527082315773431414812) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839167571) (lf 8855392024062220468288) (lf 5839167571) (lf 5839167571)) (node (lf 17248952553) (lf 1153022668803866632) (lf 17248952553) (lf 17248952553))) (node (node (lf 118209782210711) (lf 1080971124496269356) (lf 9076870055333542608976) (lf 118209782210711)) (node (lf 499755) (lf 8855247890182446678046) (lf 499755) (lf 499755)) (node (lf 1810643) (lf 936833943771676680) (lf 1810643) (lf 1810643)) (node (lf 9445872513899808129212) (lf 1153056753933271052) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 4362313753) (lf 954875284275494988) (lf 4362313753) (lf 4362313753)) (node (lf 12953575609) (lf 116559775957036) (lf 12953575609) (lf 12953575609)) (node (lf 1876131) (lf 1130537657895387172) (lf 1876131) (lf 1876131)) (node (lf 3457327) (lf 9076680871163843870740) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597575) (lf 3195205) (lf 1153052356423565332) (lf 1597575)) (node (lf 10773348927598900822020) (lf 963886874261880899) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125907840344261) (lf 7822239238048180518958) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778560549) (lf 1130537659237564472) (lf 6778560549) (lf 6778560549))) (node (node (lf 9597722763) (lf 3506557) (lf 8781541981979301953572) (lf 9597722763)) (node (lf 61026049777679) (lf 109961363914776) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827885064449117683724) (lf 9298113875234985246772) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057627309) (lf 7231763262812585050120) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 86321931657363) (lf 1134996726765027356) (lf 9002902928456405270596) (lf 86321931657363)) (node (lf 65425170161703) (lf 109961632350236) (lf 65425170161703) (lf 65425170161703)) (node (lf 121510330671253) (lf 131955086458956) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664461525) (lf 9076734907762302648328) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 101715094462613) (lf 1135006073083625524) (lf 1153056760509939822) (lf 101715094462613)) (node (lf 2056363) (lf 7822338308443889827870) (lf 2056363) (lf 2056363)) (node (lf 8389369941) (lf 1130531059214909452) (lf 8389369941) (lf 8389369941)) (node (lf 3219847) (lf 7674674275065304383502) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 3211601) (lf 9076626829067826954262) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 7526974227183351070744) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466154191170060422) (lf 7822338317239982850094) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927751) (lf 936857584546742342) (lf 7449927751) (lf 7449927751))) (node (node (lf 95118293049477) (lf 810737553325326360) (lf 1153056755543883812) (lf 95118293049477)) (node (lf 12953444525) (lf 6420178592157042720796) (lf 12953444525) (lf 12953444525)) (node (lf 130305886822541) (lf 8265042165009354391606) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080995317913796782) (lf 6124994647185017716744) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7822230220957885309074) (lf 10940039198) (lf 9076897070334237114436) (lf 7822230220957885309074)) (node (lf 9076653869361651925142) (lf 9298113862040845713436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577650839) (lf 131956428636256) (lf 16577650839) (lf 16577650839)) (node (lf 135805928259798) (lf 1153003977374351372) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 6241361941) (lf 954868679756505152) (lf 6241361941) (lf 6241361941)) (node (lf 12953559197) (lf 8855446048566051340318) (lf 12953559197) (lf 12953559197)) (node (lf 6510338135) (lf 1130504671472320532) (lf 6510338135) (lf 6510338135)) (node (lf 3195157) (lf 9076861011850404134926) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2617319431) (lf 3408225) (lf 1153035863883120662) (lf 2617319431)) (node (lf 1400875) (lf 8855148807692109463576) (lf 1400875) (lf 1400875)) (node (lf 114912455614661) (lf 9298239972726016966702) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 1130538760359821392) (lf 1908841) (lf 1908841))) (node (node (lf 95667109314694) (lf 963877532842246168) (lf 1153052357631524902) (lf 95667109314694)) (node (lf 16308953267) (lf 94568469331996) (lf 16308953267) (lf 16308953267)) (node (lf 7584096337) (lf 8265042170506912530496) (lf 7584096337) (lf 7584096337)) (node (lf 141303419363561) (lf 7674593206973476683784) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 118207768879251) (lf 1135014319085289502) (lf 9076897071433748742214) (lf 118207768879251)) (node (lf 12416639157) (lf 95668115193886) (lf 12416639157) (lf 12416639157)) (node (lf 123159665246360) (lf 698140414741495816) (lf 123159665246360) (lf 123159665246360)) (node (lf 2056427) (lf 8707800028486463782924) (lf 2056427) (lf 2056427))) (node (node (lf 999903581552459918) (lf 954873077803057219) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228243487) (lf 7379562415175108132908) (lf 4228243487) (lf 4228243487)) (node (lf 17248821469) (lf 1130538756467507222) (lf 17248821469) (lf 17248821469)) (node (lf 3162407) (lf 7231952420594004721684) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355901063) (lf 3408241) (lf 9002758795676143108132) (lf 13355901063)) (node (lf 11068532865973856010252) (lf 6715425574329711493144) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15638077641) (lf 7896107282434980642868) (lf 15638077641) (lf 15638077641)) (node (lf 15772246187) (lf 1130538762238869612) (lf 15772246187) (lf 15772246187))) (node (node (lf 1543675923) (lf 878307490923020316) (lf 8707908139066776682552) (lf 1543675923)) (node (lf 134702591025301) (lf 8855247889082935050268) (lf 134702591025301) (lf 134702591025301)) (node (lf 1744981) (lf 8855355999663247949896) (lf 1744981) (lf 1744981)) (node (lf 1990771) (lf 8707745983091911983112) (lf 1990771) (lf 1990771))) (node (node (lf 7896026205551489900690) (lf 11678277678) (lf 1153056758496673872) (lf 7896026205551489900690)) (node (lf 516123) (lf 100066161770526) (lf 516123) (lf 516123)) (node (lf 1827027) (lf 1062934733338279944) (lf 1827027) (lf 1827027)) (node (lf 210014640652350) (lf 6789077437138304417806) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 6510092317) (lf 1135019264605519939) (lf 6510092317) (lf 6510092317)) (node (lf 17248559289) (lf 138550008840236) (lf 17248559289) (lf 17248559289)) (node (lf 1892515) (lf 1130511269750145062) (lf 1892515) (lf 1892515)) (node (lf 3424565) (lf 8707754996888236507156) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 9002947938064399990804) (lf 155653)) (node (lf 10625756967207314882584) (lf 14362894422) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 680003) (lf 8855401020266358947884) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 1130534359494672422) (lf 1990819) (lf 1990819))) (node (node (lf 9740205143286557491204) (lf 3408249) (lf 8560118002699601379364) (lf 9740205143286557491204)) (node (lf 130303739125901) (lf 9297969744653746339864) (lf 130303739125901) (lf 130303739125901)) (node (lf 13758980235) (lf 7822338320538517733428) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930637) (lf 140754334629998) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12013723795) (lf 10940022812) (lf 9003074058645175894072) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 100066027552796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308434414017740820) (lf 131954818023496) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16443662515) (lf 7674737322161552801800) (lf 16443662515) (lf 16443662515))) (node (node (lf 1677910037) (lf 864790088998453300) (lf 1153052362060709992) (lf 1677910037)) (node (lf 1548459) (lf 9297978755151535980574) (lf 1548459) (lf 1548459)) (node (lf 2056403) (lf 1130537656016338952) (lf 2056403) (lf 2056403)) (node (lf 141304224686273) (lf 6125057700878335901710) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1597587) (lf 3260743) (lf 7231862349700968775702) (lf 1597587)) (node (lf 1368103) (lf 1080981565829988419) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 105564793733166) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443613413) (lf 936856485035114564) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624500363) (lf 3441023) (lf 8707800041680603316260) (lf 13624500363)) (node (lf 11142328850567594819598) (lf 116558433779736) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130306155323595) (lf 7379562420672666271798) (lf 130306155323595) (lf 130306155323595)) (node (lf 9298240007368016167084) (lf 5534689829625983565832) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 86321931657349) (lf 783715955963707422) (lf 8781587035567761784900) (lf 86321931657349)) (node (lf 101717107859607) (lf 7822338307344378200092) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104422856248672326) (lf 9298113888429124780108) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1135041812513849524) (lf 9003074032256896827400) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 12416393365) (lf 954863182198366262) (lf 12416393365) (lf 12416393365)) (node (lf 4362575917) (lf 116558836432926) (lf 4362575917) (lf 4362575917)) (node (lf 15101305045) (lf 140754333827084) (lf 15101305045) (lf 15101305045)) (node (lf 3449251) (lf 8781532962685419290638) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221568645) (lf 3359063) (lf 8707745990788493377558) (lf 13221568645)) (node (lf 1908903) (lf 8855139800492854706200) (lf 1908903) (lf 1908903)) (node (lf 40136939708425) (lf 123156980039726) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 1130533262130511942) (lf 16040927463) (lf 16040927463))) (node (node (lf 918828891447050372) (lf 900803493190197272) (lf 7674737338654227218470) (lf 918828891447050372)) (node (lf 1581229) (lf 7526983236581629083676) (lf 1581229) (lf 1581229)) (node (lf 8707854107422429315212) (lf 8265060179407863906358) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1974385) (lf 8707538817509052563464) (lf 1974385) (lf 1974385))) (node (node (lf 30238650343447) (lf 954870333990141982) (lf 8781587036667273412678) (lf 30238650343447)) (node (lf 35737953558581) (lf 7084324430306089467934) (lf 35737953558581) (lf 35737953558581)) (node (lf 14430150809) (lf 9298239993616737894484) (lf 14430150809) (lf 14430150809)) (node (lf 1112522164304265398) (lf 7674584201973245181964) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 990878240020267148) (lf 1008911880586788928) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12684992669) (lf 8264925065921484406828) (lf 12684992669) (lf 12684992669)) (node (lf 778271) (lf 1130537656821645332) (lf 778271) (lf 778271)) (node (lf 3375389) (lf 1153055654555844622) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617434119) (lf 3162467) (lf 1153051257046138902) (lf 2617434119)) (node (lf 11745452171) (lf 94568200896536) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035271) (lf 8264961099116549947444) (lf 128107132035271) (lf 128107132035271)) (node (lf 16175145189) (lf 1130534363923857512) (lf 16175145189) (lf 16175145189))) (node (node (lf 122893) (lf 1134990677303123992) (lf 1153029269094957112) (lf 122893)) (node (lf 31339638464533) (lf 6715398554930970476572) (lf 31339638464533) (lf 31339638464533)) (node (lf 132506252353737) (lf 9298077853035035983936) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194321) (lf 7305739390291907379208) (lf 16175194321) (lf 16175194321))) (node (node (lf 118207768879239) (lf 900827139401121836) (lf 9003056057440805912656) (lf 118207768879239)) (node (lf 12953526453) (lf 6715425577628246376478) (lf 12953526453) (lf 12953526453)) (node (lf 761883) (lf 1130494775062216712) (lf 761883) (lf 761883)) (node (lf 1711436585126035516) (lf 8707908114877520871436) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 253977) (lf 1080973872671359048) (lf 253977) (lf 253977)) (node (lf 12953575583) (lf 9298023798844391161900) (lf 12953575583) (lf 12953575583)) (node (lf 876645) (lf 1130512369127571492) (lf 876645) (lf 876645)) (node (lf 3326247) (lf 9002839851673342902292) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138821) (lf 3522875) (lf 8781695095570539806740) (lf 1138821)) (node (lf 1351843) (lf 16107462768) (lf 1351843) (lf 1351843)) (node (lf 1728707) (lf 7084360467899201519662) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 1130511270958104632) (lf 7315726437) (lf 7315726437))) (node (node (lf 10268778629) (lf 3187075) (lf 7674728330355460833316) (lf 10268778629)) (node (lf 12684992653) (lf 7822239225953552613400) (lf 12684992653) (lf 12684992653)) (node (lf 44535388921925) (lf 117659824472116) (lf 44535388921925) (lf 44535388921925)) (node (lf 110016382146554406048989228) (lf 140754334679156) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 46732801122323) (lf 954870333855924252) (lf 9076870042139403075640) (lf 46732801122323)) (node (lf 1499191) (lf 9297978754052024352796) (lf 1499191) (lf 1499191)) (node (lf 14295916693) (lf 8265105225299742343240) (lf 14295916693) (lf 14295916693)) (node (lf 68727329415253) (lf 9002902895471056437256) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3825410071) (lf 13087703092) (lf 9076870070726705397868) (lf 3825410071)) (node (lf 1564843) (lf 7822284265248361283614) (lf 1564843) (lf 1564843)) (node (lf 9224371956932425629850) (lf 140747891343368) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304157569216) (lf 7674584203072756809742) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 1409359877) (lf 3408201) (lf 8781388851895389683734) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 1135030259721961539) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 9298023799943902789678) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 1062957274601717828) (lf 16443547813) (lf 16443547813))) (node (node (lf 3020136461) (lf 702645109250031640) (lf 1153035864822644772) (lf 3020136461)) (node (lf 11745419407) (lf 138548666662936) (lf 11745419407) (lf 11745419407)) (node (lf 130305886871693) (lf 7896071254737473241142) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007367613317292) (lf 7674512142180183867400) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 117108257235077) (lf 878300893987373086) (lf 8707908145663846449220) (lf 117108257235077)) (node (lf 135801968418983) (lf 9298077833243826683932) (lf 135801968418983) (lf 135801968418983)) (node (lf 14430134471) (lf 117661971955796) (lf 14430134471) (lf 14430134471)) (node (lf 7986896951) (lf 1153052355618258952) (lf 7986896951) (lf 7986896951))) (node (node (lf 253979) (lf 900827140743299136) (lf 253979) (lf 253979)) (node (lf 4094074909) (lf 138549069316126) (lf 4094074909) (lf 4094074909)) (node (lf 14832804045) (lf 1062934733740933134) (lf 14832804045) (lf 14832804045)) (node (lf 3178761) (lf 8707800029585975410702) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074183301) (lf 3490135) (lf 8707754997987748134934) (lf 11074183301)) (node (lf 1351817) (lf 6641539518842936737816) (lf 1351817) (lf 1351817)) (node (lf 57729796874309) (lf 8265096203806836424750) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577847527) (lf 140750777180230) (lf 16577847527) (lf 16577847527))) (node (node (lf 1171471) (lf 10201096216) (lf 9002947947960004640806) (lf 1171471)) (node (lf 131954281660588) (lf 8264852999531353325596) (lf 131954281660588) (lf 131954281660588)) (node (lf 5436448841) (lf 131953610063926) (lf 5436448841) (lf 5436448841)) (node (lf 62129722695761) (lf 1153003977105915912) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 47830836371463) (lf 1008895937332641822) (lf 8707908146763358076998) (lf 47830836371463)) (node (lf 4362543159) (lf 7895981169550786134046) (lf 4362543159) (lf 4362543159)) (node (lf 15101239497) (lf 137997836312584) (lf 15101239497) (lf 15101239497)) (node (lf 7852597305) (lf 7674674273965792755724) (lf 7852597305) (lf 7852597305))) (node (node (lf 1302559) (lf 1135012667535679552) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 7822230229749414133804) (lf 4362592311) (lf 4362592311)) (node (lf 123160269340830) (lf 1130494776001740822) (lf 123160269340830) (lf 123160269340830)) (node (lf 3244321) (lf 8707538824106122330132) (lf 3244321) (lf 3244321)))) (node (node (node (lf 10134560903) (lf 3211625) (lf 1153056754604359702) (lf 10134560903)) (node (lf 24741897609229) (lf 9297933715856727310360) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595147913) (lf 7527136372163099492404) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925227) (lf 140754334580840) (lf 1925227) (lf 1925227))) (node (node (lf 663567) (lf 878288799225069596) (lf 1153030368606601272) (lf 663567)) (node (lf 93091568025198314593337380) (lf 9297942725255005323292) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 131956429430984) (lf 131954281152576) (lf 131956429430984) (lf 131956429430984)) (node (lf 17248952557) (lf 8781478916191355863048) (lf 17248952557) (lf 17248952557))) (node (node (lf 118209782145171) (lf 1008900880973979692) (lf 9076861048134287851600) (lf 118209782145171)) (node (lf 864792845495992472) (lf 98966650126366) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 680011) (lf 1130511267736879112) (lf 680011) (lf 680011)) (node (lf 9445872513900345131228) (lf 9076861010750892507148) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 794655) (lf 13690830915) (lf 794655) (lf 794655)) (node (lf 864796144030826654) (lf 8855337969871575646252) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1925349) (lf 1062939682415673380) (lf 1925349) (lf 1925349)) (node (lf 3457325) (lf 7674728321559367811092) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 9003074038853966594068) (lf 1138823)) (node (lf 1351717) (lf 16912449603) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 7084369475098456277038) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 1062950677531951160) (lf 7315693605) (lf 7315693605))) (node (node (lf 900803497552822404) (lf 3416479) (lf 7674737337554715590692) (lf 900803497552822404)) (node (lf 8707709974640019669132) (lf 7822284261949826400280) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551661581) (lf 7896161325630509187124) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091621) (lf 6789032397843495747592) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 46732801187861) (lf 1080953531236483100) (lf 7674737355146901635140) (lf 46732801187861)) (node (lf 65424767508503) (lf 7822284264148849655836) (lf 65424767508503) (lf 65424767508503)) (node (lf 16443416773) (lf 116561923440716) (lf 16443416773) (lf 16443416773)) (node (lf 7852433461) (lf 8707800026287440527368) (lf 7852433461) (lf 7852433461))) (node (node (lf 31337759285257) (lf 963877534721294388) (lf 1153056760375722092) (lf 31337759285257)) (node (lf 1466523) (lf 9298023791147809767454) (lf 1466523) (lf 1466523)) (node (lf 8389402717) (lf 1130494775330652172) (lf 8389402717) (lf 8389402717)) (node (lf 1157563658807279808) (lf 6789149494732342476814) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 2483134469) (lf 3440973) (lf 1153012774138593302) (lf 2483134469)) (node (lf 15503646887) (lf 6346382606463792283672) (lf 15503646887) (lf 15503646887)) (node (lf 1035945575462789314) (lf 8855337970971087274030) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449944167) (lf 1130538759554515012) (lf 7449944167) (lf 7449944167))) (node (node (lf 95118293049483) (lf 878288798956634136) (lf 1153051257985663012) (lf 95118293049483)) (node (lf 96218744414351) (lf 9298167903037351002136) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323533) (lf 109963377180726) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449927727) (lf 9002677715489687502856) (lf 7449927727) (lf 7449927727))) (node (node (lf 117110136348821) (lf 878307491057238046) (lf 9076861041537218084932) (lf 117110136348821)) (node (lf 135801968320663) (lf 131951865233436) (lf 135801968320663) (lf 135801968320663)) (node (lf 14967038103) (lf 123159664394326) (lf 14967038103) (lf 14967038103)) (node (lf 7986896951) (lf 8707502790911056789516) (lf 7986896951) (lf 7986896951))) (node (node (lf 1269899) (lf 12885450816) (lf 1269899) (lf 1269899)) (node (lf 8389107741) (lf 9298113863140357341214) (lf 8389107741) (lf 8389107741)) (node (lf 14832738461) (lf 140754333843470) (lf 14832738461) (lf 14832738461)) (node (lf 3326217) (lf 1153035863346249742) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1105927) (lf 3473755) (lf 8781587010278994346006) (lf 1105927)) (node (lf 1908873) (lf 7822131139562495524888) (lf 1908873) (lf 1908873)) (node (lf 12101532530700077023300) (lf 8855401021365870575662) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16577781927) (lf 1062963871671484496) (lf 16577781927) (lf 16577781927))) (node (node (lf 96217938911367) (lf 954870333587488792) (lf 1153049059096592422) (lf 96217938911367)) (node (lf 12148170899) (lf 6641602571436743295004) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192777) (lf 8855401025763917086774) (lf 62128917192777) (lf 62128917192777)) (node (lf 1657386792527921232) (lf 8707601867903835865096) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 84023517546404981246148614) (lf 1080971123556745246) (lf 9076861042636729712710) (lf 84023517546404981246148614)) (node (lf 4362543129) (lf 6715398556030482104350) (lf 4362543129) (lf 4362543129)) (node (lf 123159665344712) (lf 1130481580922486792) (lf 123159665344712) (lf 123159665344712)) (node (lf 206715971502136) (lf 1153029266142167052) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 855771350710796430) (lf 13423108168) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228309039) (lf 7084369473998944649260) (lf 4228309039) (lf 4228309039)) (node (lf 17248821471) (lf 1130531059885998102) (lf 17248821471) (lf 17248821471)) (node (lf 3260709) (lf 7674584206371291693076) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208351879) (lf 3244399) (lf 7674593222366639472676) (lf 11208351879)) (node (lf 11068532865973856059428) (lf 7822203197156533583896) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15638012101) (lf 8855301945472603127860) (lf 15638012101) (lf 15638012101)) (node (lf 15906726091) (lf 1130537662727225452) (lf 15906726091) (lf 15906726091))) (node (node (lf 663561) (lf 783715955829489692) (lf 9002947957855609290808) (lf 663561)) (node (lf 134702322573461) (lf 98966515908636) (lf 134702322573461) (lf 134702322573461)) (node (lf 14295916691) (lf 9298113881832055013440) (lf 14295916691) (lf 14295916691)) (node (lf 16175145169) (lf 7305793433487435923464) (lf 16175145169) (lf 16175145169))) (node (node (lf 118209782145159) (lf 1135001675037114412) (lf 1153052360450097232) (lf 118209782145159)) (node (lf 499739) (lf 9297969747952281223198) (lf 499739) (lf 499739)) (node (lf 1810635) (lf 1130517864806744072) (lf 1810635) (lf 1810635)) (node (lf 9335178535360133824700) (lf 6051198666989325418510) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6509797401) (lf 963882476215304259) (lf 6509797401) (lf 6509797401)) (node (lf 17248559295) (lf 117659287601196) (lf 17248559295) (lf 17248559295)) (node (lf 1925351) (lf 1130538757407031332) (lf 1925351) (lf 1925351)) (node (lf 3506479) (lf 1153029266679037972) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204363) (lf 3293509) (lf 1153055654958497812) (lf 1204363)) (node (lf 88255274414894044026257412) (lf 1008922871206674499) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 112713432342661) (lf 7896026214343152943150) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906709733) (lf 1130538758749208632) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476770955) (lf 3539325) (lf 9002902910864219226148) (lf 11476770955)) (node (lf 11142112669538808283150) (lf 8265042148516679974936) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 100344827939109294114947084) (lf 8265105214304626065460) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590605) (lf 8707502788712033533960) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 99516071190675) (lf 1134992876326379548) (lf 9076689904751377694788) (lf 99516071190675)) (node (lf 65424633159703) (lf 7896107269240841109532) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470204565) (lf 138552156323916) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664461493) (lf 1153035862943596552) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10268893333) (lf 1135014320561684532) (lf 1153056760912593012) (lf 10268893333)) (node (lf 2056347) (lf 7896125284738862252062) (lf 2056347) (lf 2056347)) (node (lf 6241820701) (lf 1062934733606715404) (lf 6241820701) (lf 6241820701)) (node (lf 3293443) (lf 8781478919489890746382) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630814725) (lf 3375445) (lf 1153022669743390742) (lf 4630814725)) (node (lf 1368229) (lf 85772107743256) (lf 1368229) (lf 1368229)) (node (lf 1035945575395639430) (lf 8265060175009817395246) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927719) (lf 1130517868967493702) (lf 7449927719) (lf 7449927719))) (node (node (lf 112710479093893) (lf 819744752580083736) (lf 7674674288259443916838) (lf 112710479093893)) (node (lf 16174669997) (lf 6641539521041959993372) (lf 16174669997) (lf 16174669997)) (node (lf 8707854109071898132676) (lf 8855337975369133785142) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080995317913796782) (lf 6789077433839769534472) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7822230218758660702340) (lf 10603749406) (lf 1153055658179723332) (lf 7822230218758660702340)) (node (lf 9076626847213796245654) (lf 8855401011470265925660) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 138553498501216) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805928259766) (lf 6125057699778824273932) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 6241361933) (lf 954870336271843392) (lf 6241361933) (lf 6241361933)) (node (lf 16980123837) (lf 9298167906335885885470) (lf 16980123837) (lf 16980123837)) (node (lf 794719) (lf 1130512368053829652) (lf 794719) (lf 794719)) (node (lf 3277077) (lf 1153051256509267982) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764803079) (lf 3440993) (lf 8707908120375079010326) (lf 4764803079)) (node (lf 3154485291) (lf 9297870665461944008728) (lf 3154485291) (lf 3154485291)) (node (lf 13490512069) (lf 7084369478396991160372) (lf 13490512069) (lf 13490512069)) (node (lf 7584161893) (lf 140751448268880) (lf 7584161893) (lf 7584161893))) (node (node (lf 95668115988618) (lf 1008913529116033048) (lf 1153056755678101542) (lf 95668115988618)) (node (lf 8929043885775664726162) (lf 7895981168451274506268) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12396716473473078755400) (lf 112163071557696) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507192074449) (lf 8707610875103090622472) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 87421443301511) (lf 810742501865848876) (lf 1153055658313941062) (lf 87421443301511)) (node (lf 101717107974297) (lf 7822203200455068467230) (lf 101717107974297) (lf 101717107974297)) (node (lf 123159531028632) (lf 1130485978969063432) (lf 123159531028632) (lf 123159531028632)) (node (lf 2072701) (lf 8781587004781436207116) (lf 2072701) (lf 2072701))) (node (node (lf 2080612377) (lf 954873085252239432) (lf 2080612377) (lf 2080612377)) (node (lf 516143) (lf 7527136367765052981292) (lf 516143) (lf 516143)) (node (lf 141302345474257) (lf 140747891458070) (lf 141302345474257) (lf 141302345474257)) (node (lf 3211559) (lf 7305739396888977145876) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13356032135) (lf 3457393) (lf 9076545771971115532324) (lf 13356032135)) (node (lf 11611234469) (lf 7084360455804573614104) (lf 11611234469) (lf 11611234469)) (node (lf 14027399305) (lf 8265042163909842763828) (lf 14027399305) (lf 14027399305)) (node (lf 9224444023324234301610) (lf 140753327317100) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5570224147) (lf 900805692213452828) (lf 8781695115361749106744) (lf 5570224147)) (node (lf 103915996881045) (lf 9297969746852769595420) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327135043605) (lf 9298077857433082495048) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913395) (lf 8781532959386884407304) (lf 7986913395) (lf 7986913395))) (node (node (lf 7896026202252887867526) (lf 13087653934) (lf 9076861061328427384936) (lf 7896026202252887867526)) (node (lf 417835) (lf 7822239229252087496734) (lf 417835) (lf 417835)) (node (lf 1827019) (lf 1130533257969762312) (lf 1827019) (lf 1827019)) (node (lf 210014640521278) (lf 7674521152677973508110) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 532505) (lf 14227767363) (lf 532505) (lf 532505)) (node (lf 1153027620231151800) (lf 7896161321232462676012) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990891) (lf 1130512369261789222) (lf 1990891) (lf 1990891)) (node (lf 3359031) (lf 1153030366190682132) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 548871) (lf 3391803) (lf 9076734914359372414996) (lf 548871)) (node (lf 303139) (lf 15033720928) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 8855446056262632734764) (lf 1614019) (lf 1614019)) (node (lf 1597603) (lf 1130537658029604902) (lf 1597603) (lf 1597603))) (node (node (lf 10268778631) (lf 3424633) (lf 8707691955289546227748) (lf 10268778631)) (node (lf 12684992677) (lf 7084369463003828371480) (lf 12684992677) (lf 12684992677)) (node (lf 15772246155) (lf 8855355988668131672116) (lf 15772246155) (lf 15772246155)) (node (lf 68727060930605) (lf 1130538762775740532) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14161207443) (lf 10469531676) (lf 9076861034940148318264) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 7822239228152575868956) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308438262509764628) (lf 138551887888456) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577880275) (lf 8560181037701221892104) (lf 16577880275) (lf 16577880275))) (node (node (lf 13745439023113) (lf 900827139937992756) (lf 9076897090125446414440) (lf 13745439023113)) (node (lf 1548443) (lf 7379562407478526738462) (lf 1548443) (lf 1548443)) (node (lf 1728667) (lf 1107970729612066824) (lf 1728667) (lf 1728667)) (node (lf 141304224555201) (lf 6789140487533087719438) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 7305649325995941199894) (lf 7158066364012550996100)) (node (lf 10847144912193109418018) (lf 1135024762163740739) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8412634141899923931268) (lf 7822284274044454305838) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 1130517868833275972) (lf 15906676933) (lf 15906676933))) (node (node (lf 7453250302387237781643) (lf 3473791) (lf 8781587017975575740452) (lf 7453250302387237781643)) (node (lf 11745452199) (lf 117657945423896) (lf 11745452199) (lf 11745452199)) (node (lf 114912724082829) (lf 7527136373262611120182) (lf 114912724082829) (lf 114912724082829)) (node (lf 8855504637150434525356) (lf 6789068426640514777096) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 99516339658901) (lf 878297595452440606) (lf 9002947964452679057476) (lf 99516339658901)) (node (lf 135802102669479) (lf 7896125283639350624284) (lf 135802102669479) (lf 135802102669479)) (node (lf 12617996332616565440534) (lf 8855401037858544992332) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1103514964915290292) (lf 9076861008551869251592) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12416393353) (lf 963870381587324982) (lf 12416393353) (lf 12416393353)) (node (lf 4362575901) (lf 117658348077086) (lf 4362575901) (lf 4362575901)) (node (lf 15101305037) (lf 1130504671069667342) (lf 15101305037) (lf 15101305037)) (node (lf 3482023) (lf 9076680867865308987406) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000375941) (lf 3408215) (lf 1153029266813255702) (lf 10000375941)) (node (lf 15637880999) (lf 9297861658262689251352) (lf 15637880999) (lf 15637880999)) (node (lf 57729796874311) (lf 131953073193006) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577798375) (lf 1130534361642156102) (lf 16577798375) (lf 16577798375))) (node (node (lf 918828892453707914) (lf 900827138058944536) (lf 1153030367398641702) (lf 918828892453707914)) (node (lf 1974445) (lf 86871887822876) (lf 1974445) (lf 1974445)) (node (lf 8707854109071898083468) (lf 116560447045686) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856946281) (lf 8781325793804024987656) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 47830836387863) (lf 963859941058854942) (lf 9002947965552190685254) (lf 47830836387863)) (node (lf 31339772813337) (lf 7527046288075924013086) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101255881) (lf 8855446079352376918102) (lf 15101255881) (lf 15101255881)) (node (lf 7986913385) (lf 8560027917512914272268) (lf 7986913385) (lf 7986913385))) (node (node (lf 990895282651873428) (lf 1008911876090257472) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 16980091053) (lf 7084360466799689891884) (lf 16980091053) (lf 16980091053)) (node (lf 15101321431) (lf 1130538756333289492) (lf 15101321431) (lf 15101321431)) (node (lf 3473693) (lf 1153056754067488782) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764917767) (lf 3195235) (lf 9076870023447705403414) (lf 4764917767)) (node (lf 15771984011) (lf 7822194189957278826520) (lf 15771984011) (lf 15771984011)) (node (lf 114912455614601) (lf 8855256909476329340980) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241481) (lf 1130537662458789992) (lf 15638241481) (lf 15638241481))) (node (node (lf 5435940877) (lf 1135014318682636312) (lf 7674737348549831868472) (lf 5435940877)) (node (lf 64325255864357) (lf 7084333436405832597532) (lf 64325255864357) (lf 64325255864357)) (node (lf 123159329734856) (lf 116561118134336) (lf 123159329734856) (lf 123159329734856)) (node (lf 141303419347177) (lf 7674674271766769500168) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 118209782161559) (lf 918841537910636588) (lf 9076843033735778336848) (lf 118209782161559)) (node (lf 106115288703129) (lf 7084360459103108497438) (lf 106115288703129) (lf 106115288703129)) (node (lf 778323) (lf 828747552714588168) (lf 778323) (lf 778323)) (node (lf 14020088509751603462204) (lf 9076842996352382992396) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 4362330137) (lf 1080973874818842696) (lf 4362330137) (lf 4362330137)) (node (lf 12819292335) (lf 109962706092076) (lf 12819292335) (lf 12819292335)) (node (lf 827427) (lf 936838892849070116) (lf 827427) (lf 827427)) (node (lf 3375405) (lf 9076626827968315326484) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 9003056024455457079316) (lf 1204357)) (node (lf 1368227) (lf 16107044931) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 98967723868206) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 1130512370469748792) (lf 7852597349) (lf 7852597349))) (node (node (lf 110511187370117) (lf 3219847) (lf 8560172045895129923620) (lf 110511187370117)) (node (lf 15906218125) (lf 8264961083723387158552) (lf 15906218125) (lf 15906218125)) (node (lf 59928551710789) (lf 123157382692916) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104396091627) (lf 140753998102555) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 29139004497941) (lf 963856087936163868) (lf 1153052358839484472) (lf 29139004497941)) (node (lf 34638441930791) (lf 7379562406379015110684) (lf 34638441930791) (lf 34638441930791)) (node (lf 117112149942421) (lf 8855446071655795523656) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389566549) (lf 9076689871766028861448) (lf 8389566549) (lf 8389566549))) (node (node (lf 31337759301641) (lf 954862087988478004) (lf 1153052362329145452) (lf 31337759301641)) (node (lf 1564827) (lf 7896071241543333707806) (lf 1564827) (lf 1564827)) (node (lf 1810525) (lf 140754333794312) (lf 1810525) (lf 1810525)) (node (lf 141304157438144) (lf 8560027918612425900046) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 2483101701) (lf 3457353) (lf 9076536757075279380502) (lf 2483101701)) (node (lf 12282355879) (lf 1135030264486920288) (lf 12282355879) (lf 12282355879)) (node (lf 12027736542807803314182) (lf 109962840309806) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15369543845) (lf 1130533261996294212) (lf 15369543845) (lf 15369543845))) (node (node (lf 5167620109) (lf 878287699444989976) (lf 8707908128071660404772) (lf 5167620109)) (node (lf 16040452263) (lf 8855392002071987912728) (lf 16040452263) (lf 16040452263)) (node (lf 121510062301381) (lf 8265006136212335362102) (lf 121510062301381) (lf 121510062301381)) (node (lf 1957999) (lf 8559955857719852957704) (lf 1957999) (lf 1957999))) (node (node (lf 117110136316053) (lf 819741998096760862) (lf 9003056050843736145988) (lf 117110136316053)) (node (lf 135801968418967) (lf 116558702215196) (lf 135801968418967) (lf 135801968418967)) (node (lf 14430134423) (lf 123159530176596) (lf 14430134423) (lf 14430134423)) (node (lf 974935) (lf 1153055654153191432) (lf 974935) (lf 974935))) (node (node (lf 1286299) (lf 918839888039215168) (lf 1286299) (lf 1286299)) (node (lf 8389107765) (lf 7896161313535881281566) (lf 8389107765) (lf 8389107765)) (node (lf 16980353237) (lf 1071941932995690510) (lf 16980353237) (lf 16980353237)) (node (lf 3211529) (lf 8781587005880947834894) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 1153030366324899862) (lf 13221666949)) (node (lf 1908901) (lf 7084261376612771282968) (lf 1908901) (lf 1908901)) (node (lf 44535120437257) (lf 8855392014166615818286) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 140754334302278) (lf 16040911047) (lf 16040911047))) (node (node (lf 3154239499) (lf 13087473688) (lf 9076734924254977064998) (lf 3154239499)) (node (lf 1466419) (lf 8855148809891132719132) (lf 1466419) (lf 1466419)) (node (lf 62128917192781) (lf 138550679928886) (lf 62128917192781) (lf 62128917192781)) (node (lf 1657386792662171752) (lf 7231862342004387381256) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 47832447049751) (lf 1008913529518686238) (lf 9003056051943247773766) (lf 47832447049751)) (node (lf 3825655833) (lf 8264916051025648255006) (lf 3825655833) (lf 3825655833)) (node (lf 15101239449) (lf 698134917183275016) (lf 15101239449) (lf 15101239449)) (node (lf 206716105818216) (lf 8560117989505461846028) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 2080563215) (lf 1135014321366990912) (lf 2080563215) (lf 2080563215)) (node (lf 4362592303) (lf 8264952087519248678956) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 1130504671606538262) (lf 1843297) (lf 1843297)) (node (lf 3178789) (lf 1153003977911222292) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208302727) (lf 3309929) (lf 6789149506826970382372) (lf 11208302727)) (node (lf 59926403964965) (lf 6715398552731947221016) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027399365) (lf 105565196386356) (lf 14027399365) (lf 14027399365)) (node (lf 7449976939) (lf 1071986464089030764) (lf 7449976939) (lf 7449976939))) (node (node (lf 106505) (lf 774708756574732316) (lf 8560226100085774745656) (lf 106505)) (node (lf 93091568025198314593337364) (lf 6715425576528734748700) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1080987069898653896) (lf 138551351017536) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16175177937) (lf 9002839845076273135624) (lf 16175177937) (lf 16175177937))) (node (node (lf 100615985488007) (lf 1080958479508570156) (lf 1153051260938453072) (lf 100615985488007)) (node (lf 516157) (lf 7822230222052832739358) (lf 516157) (lf 516157)) (node (lf 12765570287955020955674) (lf 891797947497889800) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 9445872513900345131196) (lf 1153051256375050252) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6510092319) (lf 13691805772) (lf 6510092319) (lf 6510092319)) (node (lf 1581121) (lf 7896125292435443646508) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 1130533259848810532) (lf 1990885) (lf 1990885)) (node (lf 3359023) (lf 8560172037099036901396) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 9076861015148939018260) (lf 1204359)) (node (lf 55528894341157) (lf 16913031292) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115943859833552900) (lf 7379517380278345973806) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 1130533261190987832) (lf 7852564549) (lf 7852564549))) (node (node (lf 1138699) (lf 3441021) (lf 8560181053094384680996) (lf 1138699)) (node (lf 1433647) (lf 8265006119719660945432) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947140) (lf 8265096207105371308084) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104396091597) (lf 8707493781512778776584) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 83417800140907063963435012) (lf 1080949679992627228) (lf 8560181070686570725444) (lf 83417800140907063963435012)) (node (lf 65424633258023) (lf 8265006121918684200988) (lf 65424633258023) (lf 65424633258023)) (node (lf 14295802005) (lf 117661435084876) (lf 14295802005) (lf 14295802005)) (node (lf 68727329169461) (lf 8781587002582412951560) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3825410057) (lf 1008905279020490804) (lf 9076897093423981297774) (lf 3825410057)) (node (lf 2056371) (lf 109961766567966) (lf 2056371) (lf 2056371)) (node (lf 6510321693) (lf 1130504670935449612) (lf 6510321693) (lf 6510321693)) (node (lf 3187075) (lf 9076545759876487626766) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 3457357) (lf 7674674279463350894614) (lf 4630618117)) (node (lf 15503515783) (lf 7084252369413516525592) (lf 15503515783) (lf 15503515783)) (node (lf 963880284776317062) (lf 9298059828740921819182) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274567) (lf 140750642962500) (lf 7047274567) (lf 7047274567))) (node (node (lf 112710479093899) (lf 774708756306296856) (lf 9076870031144286797860) (lf 112710479093899)) (node (lf 8781505959233624260750) (lf 9298239960631389061144) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960629957) (lf 7822320307239519846454) (lf 130306960629957) (lf 130306960629957)) (node (lf 13503521126143666995246) (lf 9076464691784659927048) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 6641530511650192507012) (lf 900806791725080606) (lf 1153051260133146692) (lf 6641530511650192507012)) (node (lf 7010591510958326464662) (lf 138548935098396) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577650887) (lf 131955757547606) (lf 16577650887) (lf 16577650887)) (node (lf 7986667575) (lf 8707529812508821061644) (lf 7986667575) (lf 7986667575))) (node (node (lf 1286173) (lf 13087801408) (lf 1286173) (lf 1286173)) (node (lf 12953559221) (lf 8265105202209998159902) (lf 12953559221) (lf 12953559221)) (node (lf 16980353181) (lf 698140415546802196) (lf 16980353181) (lf 16980353181)) (node (lf 3457297) (lf 8707908115977032499214) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1006706695) (lf 3318163) (lf 9002947939163911618582) (lf 1006706695)) (node (lf 15637880969) (lf 7895918115857467949080) (lf 15637880969) (lf 15637880969)) (node (lf 12101424440460528091144) (lf 8855446057362144362542) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15503777959) (lf 1130533262801600592) (lf 15503777959) (lf 15503777959))) (node (node (lf 783713206178758790) (lf 963859940656201752) (lf 9076861025044543668262) (lf 783713206178758790)) (node (lf 16308936883) (lf 6715389547731715719196) (lf 16308936883) (lf 16308936883)) (node (lf 6510223433) (lf 9298167919530025418806) (lf 6510223433) (lf 6510223433)) (node (lf 141303419363565) (lf 1153011673687425032) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 87421443301523) (lf 1134996726899245086) (lf 1153051260267364422) (lf 87421443301523)) (node (lf 11511056563710617616408) (lf 7084333437505344225310) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 123159665344664) (lf 698139315229851656) (lf 123159665344664) (lf 123159665344664)) (node (lf 2072827) (lf 8707754992490189996044) (lf 2072827) (lf 2072827))) (node (node (lf 999886538786652302) (lf 13422362691) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228309023) (lf 7896026213243641315372) (lf 4228309023) (lf 4228309023)) (node (lf 141302345490641) (lf 1062934734277804054) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309861) (lf 8560027921910960783380) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3285391) (lf 8560036937906308562980) (lf 13355835527)) (node (lf 11068532857727317475340) (lf 7895990173451506008088) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13490495625) (lf 9298023803242437673012) (lf 13490495625) (lf 13490495625)) (node (lf 15906726059) (lf 1108015258624950299) (lf 15906726059) (lf 15906726059))) (node (node (lf 1225023080049508360) (lf 878297595318222876) (lf 9076734934150581715000) (lf 1225023080049508360)) (node (lf 103916265447573) (lf 7822230220953321111580) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 9298167925027583557696) (lf 14430134419) (lf 14430134419)) (node (lf 17248952529) (lf 7674728314962298044424) (lf 17248952529) (lf 17248952529))) (node (node (lf 6715326495144419672198) (lf 1135001672419401772) (lf 9076897076931306881104) (lf 6715326495144419672198)) (node (lf 516147) (lf 7084369466302363254814) (lf 516147) (lf 516147)) (node (lf 2056413) (lf 1044920334828765192) (lf 2056413) (lf 2056413)) (node (lf 7986864191) (lf 6051207674188580175886) (lf 7986864191) (lf 7986864191))) (node (node (lf 532509) (lf 1008918473160097859) (lf 532509) (lf 532509)) (node (lf 12953559225) (lf 123156845821996) (lf 12953559225) (lf 12953559225)) (node (lf 1990887) (lf 140754334023716) (lf 1990887) (lf 1990887)) (node (lf 3375413) (lf 7674737328758622568468) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335435) (lf 3342661) (lf 1153056754470141972) (lf 1335435)) (node (lf 12148121765) (lf 1135023665269669972) (lf 12148121765) (lf 12148121765)) (node (lf 125908377215173) (lf 8264961095818015064110) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443580645) (lf 140754334187576) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624254603) (lf 3359103) (lf 9076689887159191650340) (lf 13624254603)) (node (lf 11142328850567594852390) (lf 8855337958876459368472) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 100344827939107644646129676) (lf 8855446060660679245876) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127590573) (lf 8781289765007005958152) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117108257235091) (lf 1135014318951071772) (lf 1153030369411907652) (lf 117108257235091)) (node (lf 93696104730989123407855654) (lf 8855337961075482624028) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002017000365523092) (lf 7896161338824648720460) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664330421) (lf 8707908112678497615880) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10268893321) (lf 864791194952532022) (lf 10268893321) (lf 10268893321)) (node (lf 9224227824150015983770) (lf 8265060166213724373022) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369933) (lf 1130533258238197772) (lf 8389369933) (lf 8389369933)) (node (lf 3318163) (lf 9076626824669780443150) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9463472261) (lf 3391829) (lf 7305793441184017317910) (lf 9463472261)) (node (lf 11208532105) (lf 7822122132363240767512) (lf 11208532105) (lf 11208532105)) (node (lf 1646665) (lf 9298077843139431333934) (lf 1646665) (lf 1646665)) (node (lf 7986798663) (lf 1044943975603830854) (lf 7986798663) (lf 7986798663))) (node (node (lf 112711552966797) (lf 864780748853870616) (lf 1153022670817132582) (lf 112711552966797)) (node (lf 1581231) (lf 6715326497336932417564) (lf 1581231) (lf 1581231)) (node (lf 8117504253868195217548) (lf 9298059833138968330294) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131957436268718) (lf 7231799291609604079624) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 7822230220957683957892) (lf 13087522846) (lf 1153056757691367492) (lf 7822230220957683957892)) (node (lf 9076653869361651826838) (lf 9298167905236374257692) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 138554572243056) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805928128694) (lf 6789140486433576091660) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 85837127663780156267462668) (lf 963875884313002048) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685058221) (lf 9298239963929923944478) (lf 12685058221) (lf 12685058221)) (node (lf 6510338079) (lf 1130517865612050452) (lf 6510338079) (lf 6510338079)) (node (lf 3293461) (lf 9003083042754686468110) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1543626759) (lf 3473761) (lf 9076843001849941131286) (lf 1543626759)) (node (lf 3154468875) (lf 6641602569237720039448) (lf 3154468875) (lf 3154468875)) (node (lf 128106595147973) (lf 7379517383576880857140) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584161865) (lf 140754334384208) (lf 7584161865) (lf 7584161865))) (node (node (lf 95668115988614) (lf 1080953530968047640) (lf 7305793459875714990136) (lf 95668115988614)) (node (lf 1482805) (lf 8264916049926136627228) (lf 1482805) (lf 1482805)) (node (lf 123709085556937) (lf 7822338327135587500096) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194345) (lf 9002758780282980319240) (lf 16175194345) (lf 16175194345))) (node (node (lf 100615985504407) (lf 864785697394393132) (lf 1153056757825585222) (lf 100615985504407)) (node (lf 12953526455) (lf 7895990176750040891422) (lf 12953526455) (lf 12953526455)) (node (lf 778333) (lf 738675560167014408) (lf 778333) (lf 778333)) (node (lf 1711436585663037532) (lf 9002947933666353479692) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 253981) (lf 963880277192015939) (lf 253981) (lf 253981)) (node (lf 516127) (lf 105564659515436) (lf 516127) (lf 516127)) (node (lf 17248821457) (lf 140754333909014) (lf 17248821457) (lf 17248821457)) (node (lf 3227943) (lf 7674674278363839266836) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122313) (lf 3482023) (lf 7231952429390097743908) (lf 1122313)) (node (lf 11611234445) (lf 7379508360984463310872) (lf 11611234445) (lf 11611234445)) (node (lf 15638012041) (lf 8855337974269622157364) (lf 15638012041) (lf 15638012041)) (node (lf 1941613) (lf 140754334613612) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 900827138327379996) (lf 9076843020541638803512) (lf 10134659219)) (node (lf 134702322458773) (lf 7084369465202851627036) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308438262509879364) (lf 116561655005256) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7986896947) (lf 9002893888271801679880) (lf 7986896947) (lf 7986896947))) (node (node (lf 7896026205551489900678) (lf 954858784151855150) (lf 1153051262549065832) (lf 7896026205551489900678)) (node (lf 11584834534455200006170) (lf 7896026205547059920926) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 2056415) (lf 1071941932593037320) (lf 2056415) (lf 2056415)) (node (lf 210014103650366) (lf 8781325797102559870990) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 794649) (lf 14228676692) (lf 794649) (lf 794649)) (node (lf 565315) (lf 8265096202707324796972) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 1130517866820010022) (lf 1925315) (lf 1925315)) (node (lf 3424567) (lf 8560226080294565445652) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473723) (lf 1153035863748902932) (lf 77978150488493595035746308)) (node (lf 319523) (lf 15033172035) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 9298167914032467279916) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 1130538757541249062) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110511187370119) (lf 3449251) (lf 9076626836764408348708) (lf 110511187370119)) (node (lf 11611185293) (lf 7379517368183718068248) (lf 11611185293) (lf 11611185293)) (node (lf 1053954476615417994) (lf 9298077846437966217268) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 62129722466349) (lf 140753863868443) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7748434236364146507923) (lf 13087506460) (lf 1153051259327840312) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 7896026204447548293148) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916741) (lf 8855392028460266979400) (lf 14295916741) (lf 14295916741)) (node (lf 2007157) (lf 8707754990291166740488) (lf 2007157) (lf 2007157))) (node (node (lf 31337759301653) (lf 918833290969448500) (lf 1153055660595642472) (lf 31337759301653)) (node (lf 2056381) (lf 7527136360068471586846) (lf 2056381) (lf 2056381)) (node (lf 2056395) (lf 1130538755527983112) (lf 2056395) (lf 2056395)) (node (lf 141303419248833) (lf 7231862345302922264590) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1089541) (lf 3342663) (lf 7674584207470803320854) (lf 1089541)) (node (lf 10847144907794593103878) (lf 1135024766928781398) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412670170696942895236) (lf 8265006131814288850990) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676901) (lf 1044942876092203076) (lf 15906676901) (lf 15906676901))) (node (node (lf 1155085) (lf 3506559) (lf 9002947946860493013028) (lf 1155085)) (node (lf 11745452175) (lf 123155503644696) (lf 11745452175) (lf 11745452175)) (node (lf 130305886871749) (lf 105565330604086) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007368015970476) (lf 7231790284410349322248) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 117108525703317) (lf 810737553727979550) (lf 9076734940747651481668) (lf 117108525703317)) (node (lf 135802102669463) (lf 8265060165114212745244) (lf 135802102669463) (lf 135802102669463)) (node (lf 12618104422856248672278) (lf 8855446073854818779212) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1135041811574325428) (lf 1153051256106614792) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 828746454143238280) (lf 963877534855512118) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8389140541) (lf 123155906297886) (lf 8389140541) (lf 8389140541)) (node (lf 16980386013) (lf 936833944174329870) (lf 16980386013) (lf 16980386013)) (node (lf 3547567) (lf 1153029266276384782) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 3424599) (lf 7674737329858134196246) (lf 11074117765)) (node (lf 15637733513) (lf 6346391613663047041048) (lf 15637733513) (lf 15637733513)) (node (lf 44535120453641) (lf 138550143057966) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257863) (lf 1130537660177088582) (lf 15638257863) (lf 15638257863))) (node (node (lf 7527046286980775231620) (lf 918823944382414872) (lf 8707800042780114944038) (lf 7527046286980775231620)) (node (lf 16174817453) (lf 7822131141761518780444) (lf 16174817453) (lf 16174817453)) (node (lf 1712209) (lf 117659958689846) (lf 1712209) (lf 1712209)) (node (lf 62129856946257) (lf 9002686722688942260232) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 47832447000599) (lf 963857187447791646) (lf 9076734941847163109446) (lf 47832447000599)) (node (lf 3825655861) (lf 94568603549726) (lf 3825655861) (lf 3825655861)) (node (lf 15101255833) (lf 9298167937122211463254) (lf 15101255833) (lf 15101255833)) (node (lf 7986913337) (lf 8781388846397831544844) (lf 7986913337) (lf 7986913337))) (node (node (lf 990895282651873420) (lf 1008913531800387648) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 16980091037) (lf 7379508371979579588652) (lf 16980091037) (lf 16980091037)) (node (lf 15101321375) (lf 140747891441684) (lf 15101321375) (lf 15101321375)) (node (lf 3440927) (lf 6789077440436839301140) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4765048839) (lf 3342691) (lf 1153052356557783062) (lf 4765048839)) (node (lf 8633859947400709554314) (lf 8264916047727113371672) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15638012103) (lf 9297978767246163886132) (lf 15638012103) (lf 15638012103)) (node (lf 16175145161) (lf 1130538761970434152) (lf 16175145161) (lf 16175145161))) (node (node (lf 122889) (lf 734173611149213724) (lf 8560181064089500958776) (lf 122889)) (node (lf 64325255864341) (lf 95667980976156) (lf 64325255864341) (lf 64325255864341)) (node (lf 131955422757064) (lf 117660629778496) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507057856721) (lf 8560117987306438590472) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 100615985488019) (lf 13087637548) (lf 1153049061915164752) (lf 100615985488019)) (node (lf 12416622745) (lf 7379508364282998194206) (lf 12416622745) (lf 12416622745)) (node (lf 778315) (lf 1130504670667014152) (lf 778315) (lf 778315)) (node (lf 141304224719085) (lf 1153049057351761932) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6509813785) (lf 1135017065582231619) (lf 6509813785) (lf 6509813785)) (node (lf 12819292319) (lf 7822320301741961707564) (lf 12819292319) (lf 12819292319)) (node (lf 106994141370981130044981282) (lf 1130517866685792292) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391789) (lf 1153022669609173012) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 9076843000750429503508) (lf 1335429)) (node (lf 1400995) (lf 16107724912) (lf 1400995) (lf 1400995)) (node (lf 46734412161093) (lf 7896017207143898185774) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 1130517868027969592) (lf 7047258181) (lf 7047258181))) (node (node (lf 13490004101) (lf 3375485) (lf 9076680879959936892964) (lf 13490004101)) (node (lf 130304812884133) (lf 7379562404179991855128) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928820162629) (lf 131953475846196) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639757) (lf 140753998405750) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 46731190542357) (lf 1008895937198424092) (lf 1153055657374416952) (lf 46731190542357)) (node (lf 31339772698647) (lf 7527136358968959959068) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443482325) (lf 9298167929425630068808) (lf 16443482325) (lf 16443482325)) (node (lf 8389566517) (lf 1153030365385375752) (lf 8389566517) (lf 8389566517))) (node (node (lf 1677893641) (lf 954870335466537012) (lf 9076897092324469669996) (lf 1677893641)) (node (lf 2056383) (lf 8265006123018195828766) (lf 2056383) (lf 2056383)) (node (lf 6510321749) (lf 698136016963354636) (lf 6510321749) (lf 6510321749)) (node (lf 1157563658807279808) (lf 9002749776382260445198) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 4630585349) (lf 3375437) (lf 1153011674626949142) (lf 4630585349)) (node (lf 15503581351) (lf 1135039055815114819) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821732469624815622) (lf 7896107279136445759534) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041038983332) (lf 1130537660042870852) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5167751181) (lf 734173610880778264) (lf 1153049058962374692) (lf 5167751181)) (node (lf 12819226767) (lf 8265105198911463276568) (lf 12819226767) (lf 12819226767)) (node (lf 130306155323589) (lf 8855301946572114755638) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584210991) (lf 8707529810309797806088) (lf 7584210991) (lf 7584210991))) (node (node (lf 99516339626117) (lf 864780749256523806) (lf 9076843027138708570180) (lf 99516339626117)) (node (lf 105015642742935) (lf 117658213859356) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967038151) (lf 131955623329876) (lf 14967038151) (lf 14967038151)) (node (lf 974903) (lf 1153056753664835592) (lf 974903) (lf 974903))) (node (node (lf 1302683) (lf 918839882200670272) (lf 1302683) (lf 1302683)) (node (lf 4094009373) (lf 8265096195010743402526) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 1130534357884059662) (lf 14832803997) (lf 14832803997)) (node (lf 3227913) (lf 9002947934765865107470) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221798021) (lf 3391835) (lf 8560226081394077073430) (lf 13221798021)) (node (lf 1515657) (lf 7379409281792660979736) (lf 1515657) (lf 1515657)) (node (lf 57729259970569) (lf 9298113871936450363438) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 1044949473161969744) (lf 16040911015) (lf 16040911015))) (node (node (lf 3154370575) (lf 954852741401444376) (lf 1153035864956862502) (lf 3154370575)) (node (lf 3691421747) (lf 9297870667660967264284) (lf 3691421747) (lf 3691421747)) (node (lf 6510223437) (lf 8265096208204882935862) (lf 6510223437) (lf 6510223437)) (node (lf 1657386792662171728) (lf 7305649318299359805448) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 84022336846697872777953286) (lf 1080953531370700830) (lf 9076843028238220197958) (lf 84022336846697872777953286)) (node (lf 4362543157) (lf 8855211861385427648542) (lf 4362543157) (lf 4362543157)) (node (lf 14295834777) (lf 1130480481410842632) (lf 14295834777) (lf 14295834777)) (node (lf 1693418338862825528) (lf 8707691942095406694412) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 86441664369572064459407374) (lf 918844280247222339) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592287) (lf 8855247897879028072492) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457348688) (lf 1130511268676403222) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195173) (lf 6789140490831622602772) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355786375) (lf 3342697) (lf 7231871364596804927524) (lf 13355786375)) (node (lf 59926403915789) (lf 7084333434206809341976) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035269) (lf 7822284277342989189172) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449960491) (lf 1130534364192292972) (lf 7449960491) (lf 7449960491))) (node (node (lf 5435924489) (lf 774704902311346204) (lf 8707800052675719594040) (lf 5435924489)) (node (lf 101716973740181) (lf 7084360458003596869660) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728595) (lf 8265096213702441074752) (lf 1728595) (lf 1728595)) (node (lf 141303419314385) (lf 9076626821371245559816) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 118208171532423) (lf 1080958476085649452) (lf 9003083079038570184784) (lf 118208171532423)) (node (lf 499763) (lf 8264952079822667284510) (lf 499763) (lf 499763)) (node (lf 1827037) (lf 1130512367248523272) (lf 1827037) (lf 1827037)) (node (lf 9445872513900345000124) (lf 1153055654421626892) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 237593) (lf 954875276826345539) (lf 237593) (lf 237593)) (node (lf 1441187619047702584) (lf 8265060173910305767468) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876163) (lf 1130534359360454692) (lf 1876163) (lf 1876163)) (node (lf 3408175) (lf 8707745989688981749780) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 1153051256911921172) (lf 1335431)) (node (lf 10773348923200854310916) (lf 963886879429279828) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111747322053) (lf 100067235512366) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564517) (lf 1130534360702631992) (lf 7852564517) (lf 7852564517))) (node (node (lf 1006739467) (lf 3473789) (lf 8707755005684329529380) (lf 1006739467)) (node (lf 61026049810471) (lf 9298023787849274884120) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344237589254090412032012) (lf 8855392017465150701620) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091565) (lf 9076428662987640897544) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 83418980840614172431630340) (lf 1080971123422527516) (lf 8707755023276515573828) (lf 83418980840614172431630340)) (node (lf 65424633258007) (lf 9298023790048298139676) (lf 65424633258007) (lf 65424633258007)) (node (lf 16443416725) (lf 123158993305676) (lf 16443416725) (lf 16443416725)) (node (lf 139104664576181) (lf 9002947931467330224136) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 84122774184073) (lf 1080962877555081268) (lf 1153055660998295662) (lf 84122774184073)) (node (lf 1400987) (lf 112160789856286) (lf 1400987) (lf 1400987)) (node (lf 6241820749) (lf 936833944040112140) (lf 6241820749) (lf 6241820749)) (node (lf 3195139) (lf 1153012773601722382) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483200005) (lf 3178833) (lf 8781478923887937257494) (lf 2483200005)) (node (lf 100617059360903) (lf 7379400274593406222360) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035937878814244998) (lf 112161863598126) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047274535) (lf 140754334285892) (lf 7047274535) (lf 7047274535))) (node (node (lf 112711552835723) (lf 783715955561054232) (lf 9076897052742051069988) (lf 112711552835723)) (node (lf 1433773) (lf 6346391615862070296604) (lf 1433773) (lf 1433773)) (node (lf 121509793800333) (lf 7896107283534492270646) (lf 121509793800333) (lf 121509793800333)) (node (lf 131957436268774) (lf 1153002877594271752) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 7822122132367603810436) (lf 918821190502998046) (lf 1153052359644790852) (lf 7822122132367603810436)) (node (lf 9076653869361651925158) (lf 8855392004271011168284) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430036119) (lf 138552827412566) (lf 14430036119) (lf 14430036119)) (node (lf 135805189939383) (lf 9076464693983683182604) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1946329101) (lf 954868685058244672) (lf 1946329101) (lf 1946329101)) (node (lf 12953559213) (lf 8855401012569777553438) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 1130494775867523092) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 1153049057485979662) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1543577607) (lf 3375457) (lf 9076734915458884042774) (lf 1543577607)) (node (lf 1044936279761125512) (lf 8264852997332330070040) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12101532526851584983048) (lf 9298167915131978907694) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 9076870068535266164902) (lf 1130537660848177232) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 86871016292486) (lf 963853888912908312) (lf 1153051258119880742) (lf 86871016292486)) (node (lf 12282388627) (lf 7527046286976412385308) (lf 12282388627) (lf 12282388627)) (node (lf 7583965257) (lf 109964048269376) (lf 7583965257) (lf 7583965257)) (node (lf 16175194349) (lf 7305658325498614562824) (lf 16175194349) (lf 16175194349))) (node (node (lf 100615582834835) (lf 1134993975838007326) (lf 1153052359779008582) (lf 100615582834835)) (node (lf 106115288719541) (lf 7527055295275178770462) (lf 106115288719541) (lf 106115288719541)) (node (lf 117661972889752) (lf 1130484879457419272) (lf 117661972889752) (lf 117661972889752)) (node (lf 2056435) (lf 8560226075896518934540) (lf 2056435) (lf 2056435))) (node (node (lf 999903581552459926) (lf 13423370312) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 516151) (lf 8264961094718503436332) (lf 516151) (lf 516151)) (node (lf 15101305041) (lf 1130537656955863062) (lf 15101305041) (lf 15101305041)) (node (lf 3326245) (lf 8560036929110215540756) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208417415) (lf 3375473) (lf 8781397866791225835556) (lf 11208417415)) (node (lf 11068532865973856059404) (lf 8264925054926368129048) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128106595131529) (lf 7822320306140008218676) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943819) (lf 1108015261108060268) (lf 16040943819) (lf 16040943819))) (node (node (lf 1204243) (lf 864776894858919964) (lf 1153035866164822072) (lf 1204243)) (node (lf 101716973625493) (lf 8264952078723155656732) (lf 101716973625493) (lf 101716973625493)) (node (lf 8929188018558074372242) (lf 9298239982621621616704) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9445818464107210014928) (lf 8560172030501967134728) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 7895918115861830975622) (lf 864786796906020910) (lf 1153055658985029712) (lf 7895918115861830975622)) (node (lf 516139) (lf 7527091324072197799966) (lf 516139) (lf 516139)) (node (lf 1810587) (lf 1130531058946473992) (lf 1810587) (lf 1810587)) (node (lf 210014640652382) (lf 6124994650483552600078) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 794653) (lf 1080976073842098252) (lf 794653) (lf 794653)) (node (lf 17248559293) (lf 131952938975276) (lf 17248559293) (lf 17248559293)) (node (lf 1892547) (lf 1130504672680280102) (lf 1892547) (lf 1892547)) (node (lf 3391797) (lf 8560181044298291658772) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597579) (lf 3162439) (lf 6125057705276382412822) (lf 1597579)) (node (lf 12148056197) (lf 1135023662652096579) (lf 12148056197) (lf 12148056197)) (node (lf 117111747289221) (lf 7379562416274619760686) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241477) (lf 891820488761327684) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476787339) (lf 3383707) (lf 1153030367264423972) (lf 11476787339)) (node (lf 11142328842320922066958) (lf 112160387203096) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 100344827939109294114897932) (lf 9298167918430513791028) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127393965) (lf 9076437670186895654920) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 99516339626131) (lf 774708756708950046) (lf 8560226106682844512324) (lf 99516339626131)) (node (lf 93696104730989123407855638) (lf 9298059818845317169180) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 8265096220299510841420) (lf 1761367) (lf 1761367)) (node (lf 1135041812513980628) (lf 9076842994153359736840) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12416393367) (lf 864791188510081078) (lf 12416393367) (lf 12416393367)) (node (lf 1548349) (lf 8855355976573503766558) (lf 1548349) (lf 1548349)) (node (lf 6241755165) (lf 1130537656284774412) (lf 6241755165) (lf 6241755165)) (node (lf 3350935) (lf 1153022669206519822) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3424597) (lf 7674728322658879438870) (lf 10000343173)) (node (lf 1515687) (lf 7895909108658213191704) (lf 1515687) (lf 1515687)) (node (lf 44535120453701) (lf 116559910174766) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798631) (lf 1130531063107223622) (lf 7986798631) (lf 7986798631))) (node (node (lf 774704907278172292) (lf 864774695835664408) (lf 7674728331454972461094) (lf 774704907278172292)) (node (lf 1974447) (lf 7084261378811794538524) (lf 1974447) (lf 1974447)) (node (lf 8707800064226900869260) (lf 112162400469046) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131957436235950) (lf 7305586267904576503816) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 7822230220957885309060) (lf 954852741804097566) (lf 8560226107782356140102) (lf 7822230220957885309060)) (node (lf 9076653868811560468630) (lf 9298239962830412316700) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101255893) (lf 8855446078252865290324) (lf 15101255893) (lf 15101255893)) (node (lf 1112522164304265398) (lf 7231862344203410636812) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 103914386137229) (lf 963875879145463872) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058205) (lf 95669054717996) (lf 12685058205) (lf 12685058205)) (node (lf 778327) (lf 1130531059751780372) (lf 778327) (lf 778327)) (node (lf 3162391) (lf 1153052356020912142) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2617368583) (lf 3490145) (lf 1153049058022850582) (lf 2617368583)) (node (lf 11745468587) (lf 6715389545532692463640) (lf 11745468587) (lf 11745468587)) (node (lf 110514274869385) (lf 7822239241346715402292) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282160193960349040712) (lf 1062977065811017832) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 783713206178758790) (lf 1080947480969371672) (lf 7674728341350577111096) (lf 783713206178758790)) (node (lf 31339638579237) (lf 8855211860285916020764) (lf 31339638579237) (lf 31339638579237)) (node (lf 132505178579145) (lf 8265060184905422045248) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419363537) (lf 1153012773199069192) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 118208171548823) (lf 864785690951942188) (lf 8707908152260916215888) (lf 118208171548823)) (node (lf 106115288719513) (lf 8264925058224903012382) (lf 106115288719513) (lf 106115288719513)) (node (lf 761939) (lf 1130493675550572552) (lf 761939) (lf 761939)) (node (lf 1711436585663037500) (lf 9076734909961325903884) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 4362330141) (lf 963880284506996808) (lf 4362330141) (lf 4362330141)) (node (lf 12953575607) (lf 8265006130714777223212) (lf 12953575607) (lf 12953575607)) (node (lf 1153045214564942032) (lf 1130504672546062372) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3260711) (lf 8560117993903508357140) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4899020805) (lf 3252619) (lf 7305739405685070168100) (lf 4899020805)) (node (lf 15906218155) (lf 98966247473176) (lf 15906218155) (lf 15906218155)) (node (lf 8560226109437932765320) (lf 9298059832039456702516) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129722712141) (lf 1130537662861443182) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 12013707411) (lf 918820090991370268) (lf 1153049060304551992) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 7379517370382741323804) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544200348022960848916) (lf 117661166649416) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577896691) (lf 9076680864566774104072) (lf 16577896691) (lf 16577896691))) (node (node (lf 7896026205551422750854) (lf 819754099167117364) (lf 9003083092232709718120) (lf 7896026205551422750854)) (node (lf 1564861) (lf 8264961087021922041886) (lf 1564861) (lf 1564861)) (node (lf 1826971) (lf 1130534357481406472) (lf 1826971) (lf 1826971)) (node (lf 1720439936224313406) (lf 9076473702282449567758) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 6510092313) (lf 14362632278) (lf 6510092313) (lf 6510092313)) (node (lf 581699) (lf 9298113870836938735660) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 1130531060959739942) (lf 1925283) (lf 1925283)) (node (lf 3522871) (lf 8707800032884510294036) (lf 3522871) (lf 3522871)))))))
set_option maxRecDepth 524288 in
private def p34027 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7ac52c52e783c607f45dc52e58ca608e293fd27f03de290c0ee8a58a5c7078c5c452e189a246c296dd27d25b54b7e454880b86fa205440552dd863e228c3fec8870ff94b6e96c8a4103ba295a96cc1e303de2b2a96bc5af233d4b562f486b8949b4b5496b820103d6293296bd2d514ae07a454a52d583c607f40fd8b8e838f06b40e352d387c21ae293dd27b040207f40fb8a34a5a34b440fd81e903ea28c2968d2d1146a077452652d183c607bc55f52cf81320302966c1b3035a0302965c09901ad4b26107826100494b1e1888228a58b0a5435d52c3802e181a960c641257f0ffc2164f5f81e63d7a95ec64d0d6d4aee1ff8067085d4ae615880dca56f0b441ce52b5809a04da959c6bd0f554ac6082852d09ed4abe44687aca55b1af44344837a52220da44ec89d113e20ea955c70d0e5a3a12954c0150036035a953c451088a35ba952c4fd112a20fe443883ea547101423a8043084d4a8630387570e0a162a94fc3ff040e1f6440f82290e6210ba94ec4730cd14a6e1a6835319454a661e683ee910b22543a887a38f46221294bc5930eb94a561fe8410a5271f34948c88b103d4a3e1028216a51b01ac0494fc7831e06240ca8fc69b6b36d46ac81831aa936d60c781891b694a263218668a50f1d5c94346d58daa188c3b392890d454a2e1fe860f08961042944c78b05720372943c7010b154a161718611006e0862941c71d0edd4a0607e81368193075c1f480dc818b031400580c8a38f0f9c8e345618e5a1dda24fc3b10d121d8a0ebc1af03ad126624c8561093d46c62ce868323611f1e90d87c6a4ff290c0f18acca4fb07f40fb81eb146149ee93d8a4103ea2a5293dc1ef03f62c523b8c5b10ee104fe3aa876f0ee21bfc3118606827304e4006813ea4f3013421147998f5a1e5e00387990f2d19de33b8486a4ef027425280c2a4eb469c42b52738c3e1082938c611042d494e20392528f7b145c2aa479d8f3a1ef2937c6e301b949b629a8438a4d70b641ce526985a20cda933c04d0275499617390a6a4c7006c0bb526181fa05ea400c8751001495e2039256a4bf1014105804f00494976316804f0849206e42a881a8f9f22343e7525b8dfe1cfa92cc2dd06d5495e29b84610869118e23192558c8e4922929c53708c210e2928c0ff0739493e02582fd02751f5e29a873e8f3f1e7c3eb40a583660292154c2a9054a0e72926c0a101ad492e2038434a493101c21b5243880e490a923c3bb163d491633886b6a487195421b5241841a08e28d1c5a9234548fe1e181c4826304c40908024a47b04740958024a47717ec39041c58b5e071291cc6510877101c21d5237880e195421d5219835a486291ac20d0caa08e2919c5a509ba12f290bc1ad242d1eee43a87ba90e321fc43852318b4e16a4595522f8dfe1c7a916c5a5097948ae2d392298782489e3aa8770a44b223440c4843913e210a911c8930fcd48868d68858a43f210c44f888ea43b137c25e484b90c2212a90dc7a3108d46e60d691b8a43316cc90bc3b9038d485640d88550fa948462d884c2a34b16cc8d251b98b6a484a560c819111a21aa530c1af0366035a2eac4e109ba17542638a611582340c2d292150f0a485461686af07b6341490891b905862f928dcc25b0d0a46e290ac78b19ae47dc0d78cd703ae076403880d90132484c0fa8b18a4270f1c0e352118196033c8d98b94a41f1c3c1d68760a41b19c4351520ba3be1b3a904c77b05da227444f87f4a40f191433452058bd21cea901c5f50bf61ada900c5e90bd61ada8ffc64b0e752b0615e8ac08f43224434287a110f21b4a8efc89d113e21da43dc3af0d0a225c36787a58f4a21ea1d7c3af23bd47f60ee8b94a3f7469c44751f9914246b48f5c3ab23d52b0653084e109ba17542d2878b158207d466b4ac199ae47e40d681af158147e658c875523ce0f1c0e3919f23e647c425280b50b16040401291e923ef07a45ca51f5867e0e4415a51f38176071a8f8c20f04220e728f7c4830b1547b603880d68f531ea43fd831ea3d716843878760a3af475c1f751e981a607623fbc8930fed479e204840b0b1547962788500a3c713c429351afa35e1b4a8f0c68504ed477e2d091dd8d0a1d8a8edc2d104be0ef41ce4ac183d22b028ecc34f0e1e0fbc3af91d7a35a20428eac3bf23a704948cf51d18f52210c29351cf83f607d451b51cd838e070c1df813aa3970b3c18f51c98b421d828e3c1af02ba075a8e2c61d0cd1470e31484268d7f1f3435ec88b0fb1037635e85f30d7d036e06d801301b9298626e83f314c247060f48cd694c3137453083e71729298626e84e114c2340a5c2c8a910270fbc3d3c7a71025298626e8cb309ba0fcc5308b8507d22e525c2c3c919ae0d2c1f7880f0f5222741e48c2d10c71abc39787788f2b1e5443185e694c3169426e84e114c22c641d28cd694c30dfc8d28a6107462e145ecc3e9059529868d28bd903f60e8453051bf8efa46f615088a50fe321f43f851bb8d5e2f1e2e1877c94c346948cf8a61024a2f1a8dcc6cf236f0a8443b87ed913e1fb28dac0fd004946ce0d781d8a3631b3c3b191af90f246b64498890a35701a406b51a9914e1f2643087c8a34f227c44e51a5835a02f48d1c3c3038d46862fd85eb078e16d48cf81c50ee6049439241c5835a049c0e2519f835a07128cec4810975) (ReplayFast.packedGroup 6 0x187c21e8669057e4bb422e537d84864282401c51526f91b7644f880306f907460e886dd00de3b449e5c07527914e8e9d192a321151b7685081d104a21b72959c3250e791b7612990931da2420402992b300ee01c48398f8b26fe065432083ff2676020c14a82990f661ec4852880d10aa1b7432188270fc210bc96393850a3e42a418586bb0bf61cfa959d37f2102014c81392b3279641ca959c18d25654f2e03993c981ce3e2a959c08325664f1e1879384a78b06849e1c03f01254f0637f873aa77f101c323846b086d07460e893bd9da2094c85053bb880a109a9dcc5af03854ede9c690a28f7f4bac7c545e591161efa0e8c1d1214117862f285e1276b0c3c11453ad880a01249d653a38a2a145c9d1908aa76714e41938178a7630be49cac5170e490bd6153839c85df0bd4177839ca707016c9ca8082a58f081c96353538cda1a2a25bc0f902a507460e88059270511760768f4283a30744849845d096e42a4121907326a6498c81353538c7e081c18d82290fb2222c3d59352a4c7191c203926288bb191c203802f08b9498e233933e8c7b17dc2fc802483a3016c25b90a9048641cc9d4902726c212dc854805b048641cc9d49027040e18f46f38de501ce03b47c58f4301324ecc0418181032a063c8408fd3008a06fc07e81d1276220920e8c3ff085e498c28f81d101b205ec153832107394ece10387b1276321543f08227275f0a5406c526387fe10bc28f926301ad4ea61ff831b26964e149b8d371104912de25b82512102090c8398059272a4dfc02c93a8a75b12e421244b7a4da424a254c4b70952162a9d5c08300563f4a9d4c195010549b6203864508ce49b29d3c639257d4e96153827f013e099a9d1c615214d4e86381839c86631d9c3c5432b86560cc41ce539f911a21942f3539d8a360be4392539b8de242aa9ccc2f9272f063c7e953958f66203441392c0a727081c02c92c78c7e4b1a9c8c6710d494e3e1fe802f082549860cc9260a6fb10149be535ba6b61a829c6c6ff0ece1c7a22ed08b08ba10da957d2af10314e2e103863f063608a29c4d0a7270f1bfc39c537d809a4df29c2c2070c8208a29c1c24320e54de61ff9379085d4e0629c873ca6ff009c017802b1fa6422c28a84050c3e4df62398426a6f7190410383ff23fe1cf42fd851f0d7210bc14a931f904a4dc411352b9a63e4ae49bd80e708923e2c03a9092a5734c7c95c937b9da24bd69ab90a70e964dca95cd0a300a6039c7c5807300ea01c483992f521264ce444588690cbe1b0c36292b921494ce61ff8207204e1f6440f933926a210bc18590a926f3147c39e5377801200649bac6290a26109a9a4c515026d4c7e851805321164c7c768802f089e039c7c5807300ea01c483992f52126409c37c8189269109f6145827d07394c7e029806f00d601b403492f5204e41cc7c5931f000607340a79373849e42029b3d3670fc54cc600480150a2e0be409d414f840e062c187814f266208a298fd08b00de424c036907300d6409c97a90a300a64c7a9b8c8550fc14dbe2bd84baa63f110498f86f9840e11041fe865f0d861b14852936f0fb61f8c446880d10ca20644138411085e4d2c33f851f2152179c32586f90e714dbe103822926a2089c18590a9052a192c8ff936d8bf61ae29b5c28d0186122425c908b005e10429b4c0090026182c851860f051a422c25c80c2a6cf203441392bea6cb17ec36045338a6614b42c55363a52221a29b0c02b1fa603f4017908b080a4d3c0138de71bca039c7c58099004a084410781bf073a074415792ea837f0a2c0df9312a6bf1d9c9aec6a326b717ec38f535985ba1c92921c07b24854d5e31485132545470e20291c2a6ab015c0a9800301054d4e0c48082a6a30c6c9a0534f805a00a47a1534d87fe10bc0a8932f10454d2e31e8521085d4d26436934781064d1642a87b0867b1944037843886770cec1c4833ca68700f49745285840a4a129a0c20726714cfe29b8438a67b00240bb533b840e089c9598082a67318dc0318228a66f101c2195335840e03e40c3830f04524cce0a993318fbe4cbe43a87c0861301d421b430586120e04182532d8a6a10ca5e2c46f0c3e19a20bec17d18ea0ec45e2417d874e0e841d18bd082f305f400a81788e4f03f409a47238e4e17b439146ab803602d48e646a78d5617ac353532b88f6177a994c5a709c61e042ef53278b3a02bc24f868904ee4c9644b87eb90fa1faa991c70f0e2633ca990c1c301fa473298fc8691116207c960531d84b60a8298dc62d04411436286858aa62b4c5498cc1ef03fa2cc2448c25b0d5e0a8444888930fdd4c5e33886b8a62b28ec0fb8aa6a627026405f53118dfe1c82987c6290e4107661c2837f0b8e0762986c0af1eb108e61f383e9047122f698688bd03d222ba986c1e303f624ba985c3e506694c2607e8176a60f43b487886c521dd4c161ff865f085b21a4445881f08594c0e978930184024bfe0fe8a90a5fb4bf40f181fd16bd4bf653b81eb14914bee0fe92f983d6294296bd2d7154d4bde26c84d11a2d4b5e0f18ba68fcf4b5c3f352f58c6a18dc8614217840a00cc1378216a5e703f409d52f199d24bbe0fd8aa6a5db026406c52eb81320352974c09901851d063aa878c8e7b1cf42fa8740a5cf299c0f18b4ca5af224c450412182424b5a558d2e71562)) (q (ReplayFast.packedGroup 6 0x197c28f86c5111a4292114cf43000606840e8863500d603f429c8229111a222c8528869104508a610383ff0fb2207c114842f0616147c0bd4f8b89061302208c035015e10427a1c00303a2182430793a29da306dc08a441390ca104a446c64b0e7121d6956865e90cb093c00148198c6a10b23e0c0a101b1104e84081d12126000c209844121164d5c9e84413a102074484986350826409c3559073040e1d24854936704521be61859380885b0ffc21646ab8482000a209cfd32102424c0018413048241ca335d3630cbd104e0e8863507fe000c9d48de70e9642a43ed87e3214e22344069357103221bc845860f00721be420990a309f24e3485544338b0214f2213c5b30d55000e76881d1000610f422784492116424c202842700a6016402b9073204e195499f44279da20744001844f211610142249093087a19ac28a804d084e17a431490a7086614d49e7466b9da20744001844f21161124849843d0cd614dc20293d28cd73b447e9886503a2000c2249093087a409c07c81851e86147c29a90a90cd6054c3e088750fbe4d0492190729e87074476880030892424c227908b087a496c03a93771f16429c3068f42a4b7074476880030892424c21e844f2116101421a52138ca24cb27a1d2b901c218949d68f4290cb42047688003087a0744227908b089221948494de590b220f6449883c90cb10140e8874b0e92429c85493770a6a194421c48238d8a197a3d8c1010b1514669b687388a1b1464286466b86364d7a001c1d11da219ac28f80030a6a42a429b90270e92420411f907326a20c6c3ec87df111621d43d587c103124d52335ced1104619ac02c935e8cff081c14c82268cd719ac9b0902710463b440e88de50cfe42a43a290ab214e4e6c0cf80fd0a2e0be42aa813b02721c8c2ec8045242519fe335800326c2409c03c88231da21944193933925c919ae0019361204e01e4411819f1da207443d687b30f624d3c446880d10aa41cc432881910de1f84103863704520c2c930817b1fa60034015925b2152101c0e8872b0e8a42ac853866b2116116c9ba466b83a20ff430784110bce197c244866b0d8619fc851862326f9496e03c92611fa6074432890a124b6116c853908b0c1a13ec9b4c3fd08254d869b490a91da2208c9b081d10e8a429c0c4808325ca00ac2fa85e927623f4a9b4ced126c2000c328818925c94d860e887b110aa1f849a7907326a24f349a0534f847e208e4119080a5cb000c2038ed103a2020c017802b269e422c7e9845b0a2a49e421c84b926d24ae294fc2070451208e41180029bcf081c31b93b4904707443a490a90ca24e22001ced12126016c41181d10c6a0ffc6f3851f085e207c44587ab253e209442a87e11042223440c80030a724b948548745214e42ac1fc823f20e6081c114830b27320daa001d0271da2424c02d882303a218d41ff8de70a3e10bc41288550fc208fc8398207044e062400147bf8cea4e92001c29503a218d41ff8ed100b610bc40f888b0f56208444688190106009c001934f269a4f540e580cf0f7d4a7e0c081a32755379e849882326c2409c0cf8de721523b4402d81d10c6a19643a290a7047e41cc94f888b0f56205c972818f1fa60be407e85170aae499c23f53619bce42a484988231da2016c9d4935f847e41ca6f3d0931046379c193873ca67349849cb531f840e4e9c14c931ea5670a549764de7a126208c9599073204e3b440c4902726be208c768805b03a218d41ff8de70106009c017802b269e422c7e9851503464e742aa90a70c1a42ac1fc85d901ce3e2c99c81bf0132222c40b886926d6197c3b986c30f154d7e0e887b110aa1f849e59340a5cb3b4402d83ff26c2020c00493d5269d208e8408ed100b6074431a83ff0cb2095c9de851f085e207c44587ab1046409c03b93d89047074431a83ff1da2016c217882310ea1f0440f888b0f56209442a886d1042223440c820d031a020c9aa8027005e00ac9a7830b0626422c7e993d52152145497282bf056e0ab43a590a5276e429c85586c50c524d7c85153d9832a4d8602d9360a7af01dc106833325c94ef60e8865904ae4ef484053d59da20744009936926d64ae29c4c1d10e964e229c6c6232719178e2f1865ea6c34d8404153d380f210d29e8c74b214d211e2b68847110e21429e7c74521514f369e590a8a73b1bfc314939ca7970c2c39e53c98e9242a29dbc1d10cbe1d2c304860b214e4edc85553bd8e961d2485390a90dfe4ece3298738a7373f4c015937f831e020a9bec7670d414abe9578082a66b10f4924526380f2498a285c50b0b15428620380790a7610e222ec063266910de203843683a31174850864703a210f4203937d086f01bc21b537d9da211749e5845d03a210f492a90a088bb4ef422e909303a210f4850844321164ddc853937f0c8a42a43a3937d21014dfe84981d10886422c850861f087a19a49cd90a088bb11749bec251214121ce43f8872a4cb016c0c280f924c94cce0cf93b2a4cb0c6c290933327091176850845d04a63b4222ed09303a24284221908b0f7211749e448038a26155a3dcc61f10051176849937d20e642840e884432116187c840937f00ce10f47e98193279a17e432290a9258e1f6c44687b908ba10140248099084e009427c851301ee499408b53cda12642840e884432116) (q (ReplayFast.packedGroup 6 0x21a4855846921124c843a486c9213a1d2c4399098819b093c123843d000603347c18f8d1f0a18dc2348f8910ca1d2497a830b085a3dd4364874b1e8d03361278247087a000c0669029203e408402f8637103e409485592f50bc64a44185933910d211d47c89022903f093c044923920590336127824701120244047843d1e763e3c79f881f212a41d484683ff00c242ac1038f3125ea2084413830b0fb205ec11380f701fa3f5401c80cd0f2d207e001881f20e241b483780610c6a4afc948886926421b243a4874b20ee41ec35a9078903f000c798881f20fe41f4855860f25ea2084948830b244a21a40bd9321003603f43658fcf210a00e41468f48903f017c0018f4502f60c2c94f87e10d7a3d0441288692156422499087490d9642743a5909f212e207c84d4f4580be000c07e8f41253e089c963830b05323d127a4d2950912030a7a2c74b1e8a42ac94888691e8e4c8439e908e9e8f000c365873d217242d485886d5216d3d1639e909c9e831f6c3f086bd244a209443490ab21123f44307932100721d243659369213a1d2c84f909709f24e3484d4f3f88ea091a79ec5a509753cee1278247087a000c7c78f451e7a11d40728f411e763cfc03086352156227c97a92911e8e1d2418588691e923e4699086c323e53cf60728f3c9e8b03947a24f8f88d2091a7c3c30b02f53dd632f93210c1a3e1c9ab8f8e848f09041234f73806a4b62439d09b0d6b1bfc44645598c2a4da2123c25326c63e342ac82471eea3e0c35a8f89049e4df23eec51527751ad619e8f910e92093c7c245e3a052407c815805f05321b2411387dd0d7a21cc43485e30d69091e2ac93631eea000c123931b26964cc43dc8f7326ae3e3c12a8f85060a061c1738a7ea6374c7c7c6931b067a4d5c7c887451f1d4e2602193858c3e10929c0c57b0bbd3cc631b86412129091e0d293631f0a4d342ac8f312702091c7c687491f22194c39c874b0dfe3e3a9c0cf751f063e240d2937da6e63e129bdc3b9233d4dd61f181d2a6e70c3c97a5367813a0302798c0031e624d340759330a67f1b643344f319e6200f40019363267e4c7c30f93bb0a9a06840d293571ee63e147c7830526cd4cfe037925d267d4db6620814d182d4dae3229386a6cf0b9c26a8c8ca6c703ac00153618b0212f2816d02920421d24816535f838616cc211535d8b8e0752798cf3100054d3e28d91c2a69b01bc925534b80de497299fcf8d034a4d5c7c2874b1f1d4cee24180a4a3eb0f948fa5339861e0c44816455980d64a0c006819d02ee05ec1f3855923654cc67c4843f1f0d4cb65609320a64f18d495f53218c1e197a98fcf8d088a3e2298dcf8d08963e1a97ad0ab25cb4dc48ed52d989224a2a939d27321554b063128424a513480494452b98ba6162a958c3e7255b171c8d9529d8b52070a798c0eb01e23cc2941c06b24f306740495273904e1f6411352718caa10e292ec647087147ce325937aa3d301949a6414f8c6e053a8f0c059267547360d69320a34306b48e6441187fa104228cc64b0a31227e31c931e91270ec499346d58ce21b52443c759234121fe1d891e08d57101435545e180c6178243ec0672751219e1ff934a90c3019c9e3485f840a49c242ac1fd25b1214e3aa92828ac316fc2b048518c3e4a72427c5b323e5086e102821a8433081410c41bd835206f220ac3fd0829073e0d581ce8457081c115442f87fe10ba113c207044d08961038224902b0fa48f4443187fe10c23ffc8150ffd2036430885e8f6720343d9400790aa001a412c855104920d643e8834905b21f441647b590fa1ed23fcc8870ff1201e44988068f37224c3cd4831912620c2404c89f10111fee44f87fa8f9721fc3e545e790ce179a2b6c8510ad92136429856c901321342b64807909e15b21bec80906f92016403837c8f3720141be40078f36001a92dc7670c464d7292bc5fb0d45494e0d693b8a46b193499b523183464cc28edc06727090cf6203833c8613101c1844239841a08e28e4c20b2635085e3098216a347102c95850ab80ce4b0233bc4090ced1dc63aa8770a153101493c50a780f2495a852c40524e5428e03c9252a14306b48d150938b4a48c2083c1b1020d099e1078266890f102424341c1835a07020e1c1ad038507260d681c88443082c1104423880a108a214c405085119ee3ac867a8edf1d543b7476d8eaa1db23b5c7550ed510e6203843885b7084416d44f7881613da0eac1af03a9074e0d781d28ee71d543b9508b87664722212c405084910862028420a0e7194485047bf841e1efa813c07b2469222e202925c90cb01840338f828d5712c4212422987220e2c19b40038006424c11480670d5641ca0e8c1550049000e00181d1086b01ac20384690a6e10d20e8c00303a201b4813888b00ca424c32a92490006409c445806508d2424a0e8c86503a14206203851f086907468139073210207440318229000621bc9e4488b8006093c4454fd380de3d0e326924891170744001822910de42a43a4908090df11a420385350679208e9b39384903f145c9c647e38c4a4eb22acc5c70ab1104e1f291da8453424c00181d10452110497a908a8453104c00190930d5641cc11493728fb320343f142299e86074431a83ff0e961d2485390a92156145c37f938d214608a48138de70fc62034413886f085e) (ReplayFast.packedGroup 6 0x454c2038a9b22f60254792809900ea009407b92cb039642648f980830f561af42f282f50a3e05a40a89060a3e70254792805700b2418486a8169246d426604a818f1e4906fe847915323e606fc7dc42f580ea036421d82950caa42620dfc047080e082c03a8099004a03fc73c8e77259603641f481bf05e947ce04a80e71e4942de04a8f2500aa2a6c8bd918b0f561af411d90d505321312846d08f22a60254792802d005e42c4899862d213642348b5509b88b21aaa847c0951e4a016c8c58a9b22f618cc84780270092011c022913321624054307909b260942760c28082a1370254792805b21364d149bf509b953645ec8c986c30c1e1f843ea902510be441413483f9059608fc14a9099898a4352847c0951e4a41dc8c580951e4a016c54d917b0c66423c95f509788da4d3a84ac5152151423e846916b01320254792805b104e1ecc8478083032a06240c781fb03fa4414830901500e203f48c985dd07f2270c4e38024a11f0254792802d005e42c4899862d08da1aaa846c09501e63c92844c083049241c488245e38c66178a237c61f08de1aaa843c04d269d1aae02486aa909b20d4426507d85ca41f2842c07924a92a6e04a8f251536420e0768f6aa0ff186494a507d8c2e086283dc4810cf541e61688338a0eb02547928059203f090c86a4117a03e045a54dc251220a41c48c5824321aa18ec04a8f2500b209348588251220a2a6c1139023052a0a6483090751f712a6e04a8f25005a1f849a28083087a2a6c83c9152953702547928a9b088601248995079812a3c94323830920ef039c7dc507580e24bb2838c095032a3c92837c29524e541b604a80ed1e492a6e04a8f25087a111c2218a9aa05b02540c48f2495834a54560865ea05701a493c5029946e464a812c03905c60862811c063061e4a7a7e7c83f0ad93e263e7886b0cbd379e40e879f04312a6e8b591330c3e1aaa51bc643267d025604a9022821728dc94e8a9a81531b848c94095a04a02a47dc805f040e3e2480a8de708ea11a423d847d2266454c8b5917b07fa00e430790ab104248943e7928b1ee64da42448f6b007a3f3c06180950f2e042c125821921613f3e134828710be42c26f3c24f220a40940548fb900be3e2480a8253049645ec8588637250a184401b87cd0faa1f3c35e881b10d63f3c6f3865f226641849b49295033a464c27c855b09a217748b5502581523ee402f8f89202a40948b5824f220a40a48998039049642c430c82e304321f3435e825322f618dc6f38441044e41848a98299214619348c5502584a6093c8bd910508963f3c8994f899f12454c037846927893e3e3e7834704313e260d0803f048243547c493c5049e01ac129824b220a0cec830917b2162218430887db0f9e3e3c222844122d644cc9a78515231e108c17284b1043200cc7b54f8f861e062c5434f8988ea44cc23e917b01523ee40308635087a4afc41088270fb21f3c307824f049644148ed90b1068e00ec10c44118f9e0862090c06f277d02a603482530482093c8bd90d5220a40948149133205602a4225844122d6454c9e290152496429c28f845d20c102a681590292266092c858825322f604847b580330c22093c882824101523e24208803f22d61b0c7c7502ba05244cc21e808f015140a6127910504a63f3c8bd501f8f761f4a054c0a904a645ea054d01f07fa04843078f6b006a06840d2819d202a441483080f90482435410380631bce1f6c912879701524a52812c6372047090486a501f80d2024c129824122f64354090901f1ed6006c034847b08d245ac8a98f731f06205a80fc1211ed6092c85880330c22093c882901f22d63dcc40e879f250a086480a82dd05ca463c0d090218a2e04ea80fc1211ed60904127824b216210443618033220a01a423d8611278a3e3e80a92850faa206c94a848909da17748c944118066184486a8637264221ac91287cf08224a3a090c12122d63e3c120824f049643548588637204244cc225901ea04344147e7d3570e96463a7c8c125077e0a2e2d9919e824302640348fcf231618cc01e847b0126090486a824f04963e4488290b1204244cc20286ab096217c49a192cf084600941458120a04301a480f844122a606740d0924b20c2405428f845ca03f00ec308865f10d648943e79295251e122413493429f233e448c986c31fa317742754fcf856203627c8cf8f08f645aa7c7c0690d92462c7c6c2b125d93e26020803f007a42c480a8f6b1ee620743cf9285049e44127c3c43d08b61184899916b0d924c82262c637044d12fe25f857309893e1635e8f8323b6006c7c34f838c82019c35e93af044d3dd6012816701a914469968f728a1714442854283873a0a0c7a4c6751e753d1e3f588049e8b0b4417f4f418e5a2a9228dc51b08513cfe2f986a09e77026c13340cd84820332798c5b326f521ce40b8865a52242aa40fc5a70ed519ae190817a885b018c6f342478c9a10ea066c253048e10f412780cd085a41d4841937308d24252216c0cd049e091c21e842d1f063e1418792f508d23e22216c0cd048e0224001842d0cd618c431a843b20e119ae127906d08ea41bc307805d087a1d243a5907b20f211a437f9071111a41dc2f1d2bf0d9219aa216c24f087a11d4216846920fe21f497a93cb210d10b631b805d087a379c3f086bd104a)))) (q (q (ReplayFast.packedGroup 6 0x4f762c785cea7b718ac3138772a7b3096c13b53d58d1216743b253d3878e489a9e8c59d093d4f3e349927720e94f361e381c4a78f0e8c9e3881107de0ddc1ba827705da1fe43f453c7a4461fdc9e353cb86ea0bb29e4c5c50bbd4f1e13b837b05d94e463119390a77f145c2ab51c1a3822e529dec83f0a014ee611b930aa76f0f449acc5bf26b14ed61e8877aa75f212c2935089a1321b3c2b3908910f14eb62dd8e78a7571cbc3a851c1858647029d4c4f10e5a140444e877aa74f0f749ac517b878a45ea9d2c21d05fd4e8e357877ca73b15ec260539b8c4a4eea9ccc23106694e5e1d391d70ec14e562d38b1ea71b223c8d385c31cf139d62cc87511cea1d829bfc5a923a54df62d490a1233e0114059811900494d2e1d6934aa2f7169c8bd53638b52467a3a7c72f0ef63e1c3a744f389e6041a8bdc78122f54d66396877aa69f223c907534b85da1fe499fc8950ec14ce68d7875ca66b46e42da828d244d4cc60928302a65b0b1c3c452798e261d42927c109233d482e0968302a36b1abc84c51938d5e30b2297c5ed0a5d463e386870f18ed45ee34b9226a2d7226440685cea2a71cbc899cf8d1cf1441673c870d114246b494b50d58b32483a858c2f90e454266905877ca11f360c0c48dd6a11320c424d50838b8e471a792c735059e3c9283bc651266d41d69438724a0e317cc3345061914246b490750318b321c343b0502d8e1a422a814c133233d407e3448b3ea02b47ec3b04f8d8ea23e1e3d188a29ee747ec73c4f6b907e13f2792d2df0efd1426284858a9daf16a49bd4eb98e6a1dea73cc3d70e5e1dea426c84d092939d63d188949097212c4534753912a1e8c3a94bc5890e162a333c04d258114be2fd86a0898b145c391446b8b52485a058cbf71a3202c4599443b8b52071a186c07924950bd61ef835f07f509ae13582f500ce019475c42f584d63b5c0318ebe84d7015c02c805b206102a60cb9308812b11ac9a5405580aa41dc17a852f265a454c04a8641203d0256054906100aa41dc297932d22a60bd41218251012a435488287ab0d7a2182054c0a91cf2199c02a90770a5e4cb48a9843b05ea032c3568e7500e202543d687ab0f9e1af494782190752090c1288f8d21aa44147b591db044e0b7c135830d2661025604a866705ea09442629104815302a4297805505ea190c3048668812b015483b852f265a454c17a8643012a2f147924e79a162015429782f50c4240a235dc071236914be17a84730a5d199e17a80951e4a00b493c45e58c82089a297c2f50cce199421e80550c8641dc04a8f25226600bc1588251049a441485886190d7617ec26287ad244a1f3c9b4907d043213e49ac918e898b10ec04a8f2520e2020a21dd07505eb015404a8f2505ea014c02b805900b6418486a91530c9e426217ac2f5216245ec83b8055012a3c9426291530c9a01d4996933508764054015852f0f5a48942f2916b1f1a3dac7b9845b2265179602a907708c24cb2297c0951e4a020c9a785e4887740b417a90b1009641dc262915300ea0154326843b265a45ec73c8e771f0e44143a59193231e116c230852f0a8218ac17e924f272a423c00d85fb090e3ee425f506d81fe0b6a816c4c522a6015483b80750c9a4cb42a4843a9f0f0bd47c344c5812a3c942628027005e00ac0149133202a3dac81681a305ea42c4316902d0a2a0bdc7dc909aa05b0bd4858862d22f644143a5918f05fa0a1c1104fb9844202f409c44c585ea42c47dc917b012a3c9422482f5216213143d5902d0d7a21842f2502da0c241dc03880951e4a01547c69082898b02548448f2485eb45ec83b80cb00aa1ab404a8f251cea00b4836915300b6112417a807321aa13148168082898b184401687ad0f561f3c35e885f043213141d4825b267d40b683b8071205a418217ac2f520ee3e3402a506da0ee015403a906d26714d3e83b807500aa193421d80951e4a063429b9060a67f18dc02c84c5253e0b3c1e99330a6733e347b553318f361fbc150487389a221ca996c0751e85156627d855890470c2c411531f85ba086298dc5fb0e494b6636e87e504ed4b3e16e81a3027149e612690b0815302a402a5077812a41dc7925239852a0b2a439c87325292a6e3168a9a978b111c221916b22661b6e36d8bc4a46f17248d951f3887a19a28c5c70305b542de02484228fbb116c3ee509b8c5a013c21450998a6e10ea84bc02f0105423e28b87230ed2162c0a89287020213da846c5fb0bd61c927dcc23b21a93e1e12490b09537013c9dd405580aa0bd68368f6a82a314bc295858a80ab2a6c8bd80951e4a015421e84510892113c8b5915322660124258909b1116108c30485e90c5242c427c85152146463c016901520c20ba40c280f9022f045c10c4055812a3c940a880551f72016486a8053037f0aac9764151837e2a6c8bd815121621844846908f22a6462c31980951e4a020c3d687ab268a48943e786bd10da217c10c865f04d21b0c364916b23260bd486a823f220a0b8c83e9015231e011484b8f870bba44cc276848925290bd68c58a9b22f618cc262929f052a0d1c16583f9220906fe04a8f25037e03cc8b541bfa11e454c04a8f250312429c8304151a11a025479281bf202a05447dc805505ea020c0c985e58492441217ac151216e3ee20a8c1bf202a011c105908d211e) (ReplayFast.packedGroup 6 0x183c0d881ad036618f405f9427004a0c241348e01041636ac6f5805f053200eca0452cd8d7e4a3a8d5c4631cbe06bc8d5831693a701244e951ab904e394c22484411af238ac01e89d389624b32231c8271ca606bc23182531c8235e44e982531af203866cd8a6101c236aa837c443257d274e2378e2b08860c5a413c1b1036646ac6cd9423080a0124a1094191c82209c837802513a6094ca0e506fa84241bca06c2531cbd41bea10806b1baa01b470094191c8211149b9824f1c25209ea109423104e0224a064827887a41bc6d594191c820184a10942308ee397c31a92bf104e1f640d7820d127238040678226a833508c8d58d9b0092508422f806f2831508683794211b55509e0d881b3041a01ec0125425807a0302a11c4c70aee162425d906f1b5646ac6cd92cd007a50860748d78a0df50848375409a8124a3a837ca6100e63804720864100ce29840348d79088e06bc83780daa84346ac6cd84c7284206cc0d78075056e0352a10c589035a15dc0d980c5017e012425d541f835a06cc14380bea35746ac0778d78a8270aaca0951ab81ca36ac0d981af235550762228e5ea83715442a39336a83318f49245417a82e2e240ed8a90a82f07c40ef8a50a82b182c32f5413836606bc03980de9b4f16841d987629b2f369c6cb80e101ca35c26cbcd4d01d2365a6d3cd511b1e03bc6d35349836206b49a454119ada1114a0393f91ae1503ea038d74a7ef190422e44718c4a010c23893f69f1318447c4540d836206cc20280430049236e46d891103b6253253ec19305c629f2a01c46d2805502e3238668a47748ec35150718c3641c435254098d7e089a38dc04b0e35501e6b684411ad15016a02844f08a2388aa02cd71089635a2a01c5130841500602d842ea7ff18949fb4325864a1cea9fcc62508da4fde25784248c7b06c40d9863ca637122427c82dd26354fbe0d8838d072606bc0bb817f033e0cda9f5c1af062d4f96249844f25291b6e32186da9bc3378402780431ab937866b480411bc112de02b8185096d214e2d683c110a52afe1008abea7a746e40228b1a82df05a40b780248e370bf465d4693880a102425d468d8d261a3430347178e2e1c6c30353a787ce17240b881d6a72b17d42f48724a6ff0f9c0ae81d2a4f317240af81d4a48f17240af81d6a4131a5426142798c52421c9dd80bb039109d613c837104e92afe0fb81eb157d47f61f18790a3ef447c7888443227d4706226844b1e41464e8948f0108a244c28c7c23106753e1e33984869a231c3c8c84d0d878e1dba682c5b527a52c6e2da8b1a99f304941824cbb8c56088258ec5b5163932d6093925298fb0efc9fb449f8b2245ac24f4c798d2a12ea62ec5c1274d0c5e18b91f719ad30ce01285ff090d204e1d0834f102530563bd8f87069e49e25f5c72d23c52f9642291ad20592e562d491d4963b049458dc3c7233d2bfe1e391b909661dc21bec5a727dd0c5e8e08b9527ca0c5c1be49e38dd21ee425d4893814e07023fac593241d0df61be82c917d50df61be82c90fe9201612d88928feb1fd40f58d0c8feb0b2463e83b503ba4dfc58e437d95fe0df43c385c307ba1e1468889e313ca0ea41b481ab07e60fdc15e8c3303ba096c58e93eb112606b40e285a908d632ec67c8d07233e213c05a90d502320094447816104621b74166833486fb2bfc1d481ab05920af461981dd019e0f6412d8b1d077207142d4846b05ea341c8cf80a7197604242e182cf25b21b741be88050cfa1fd43e487f1185e073c14d8d11061e1c541764aff83d60b246864317972a0c5c0f58d00862f47045ca93e517ca0c5c57f8685076234141dc81c50b52467c092918f0ebe223c8d38bc7057a464a57fcb1f15fe2c6a58fc3bb0f0a0bd258dc1dd163d2bfe1dc82f50f0a0af41ee8c3527f2096c35780cf23790c5e5ca83dd23824f945f2831703ba2bfc1dc81c50b5211ac8cf8cb5014e049462e83a9163632f43c28c2f0cfa31e41f08c1504b61abc7b9c0cf27b20a843f687e498f31e140d183fa96370ea434285990ec6225c3f593d9057a305218bc31723822e545f2868516360ec45ca85c327ca39e445091ad20621d7c3878d05077207148cf812518ed2c6e1d885c30b1a1fce7b98762862f2e5418b81dd18f10c5e8e08b9527ca2f943f9831723824f943978b1b1a0b47f458c4b1b8f0a30bc1dd876f0c461b0c0e2846b233e049439293f30bea1bfc259866922f21b248c447f38b860f740ee8b1f077207148cf8d090212049463f83a9059e1cbc1a3871324110c5e8e08b9527ca0c5c58d87f298f316a49ca4c2f8776489a58dcbe50b860f740ee80eb213219f4342868721262c6c1dc924696374fbc68247f38a8e46a415e8c2e862f2e542e183dd23824f945f281ab04b6151c9ff91a905421fbc3f987f103ba1f244528b1b039e1dfc1dc85a9233e0c5c092879b075231e29ffc0cf172946a62e183dd0e6a46a29fec3b506ca0fea9fdc70f0ea14ef69de8894a7f346ec61a4bc787ba2f1a8ddc3d923754fde09281c0a7eb133484c53f38f0a1dbc91393f18c464c6e98d86a4a7df1e1491353ed8b3a1d8a9f5c72f059e4b7c3bd47058e0a13da9f4c3b507f54f9e3a88f870ef546a60a6877f2352073a9f2ca9903c62e529f0c0a727c14f8e45188951cf215743b153e1821207029efc3b907f5)) (q (ReplayFast.packedGroup 6 0x353425980c68fc71564058857f0062503c3f1807b04ad1f8e6b28031016215fca078d75087a10e429a87491b091eee2bf8d751b021eec3a58d648f7736040188d690ab2357401d80b1087a15fc6ba9405281e0c246a890a31ab201743078e711afa18cc0d881ad047e358414c82270fb61f3c10c82dd05d235540d18135001249222acc249016215fc018940f1aea50148518d59087a0c246a88e711afa0e5c1c68393035e359411d8d61056a0cd414c929488c715fc6ba855901c100c6058843d0afe35d40d881b3006218443068d5d1b024ddc92f4031816210f42bf8d75006236042318d71088a35b42bbd377249115663a48d8b1c263592231c0e10062360431284af280500c6058843d01c21f8c6a6840d0afe35d41c283930e0e00c46f0804d009e355422cc30705d219740d681b715f100c638380b1087a03843f18d4d080a15fc6ba8e711afa18cc1c2839328224e6c22c8d710d9214546aa803108c60a248e4851184920c0a231cd55284e358438381b1070a0e4c0d98d5d060e0ba44cb8219004a1f3402980750d7a2fda058c57f1aea39c46be863301c206c40d681b30aee35c436487d301623604306865f10d61f3c2888d69080a18942ac8d5d1b363d0c0128463122625b43dd86a49b371b24319865f10d21af400480530bc635b4a1380751ac22fde33f8d508ab315fc6ba86c90c66197c43486bd036206cc92f82490476014c6b28d610bc6408c6b680791ab114462bf8d750d9218cc306865f10d648940708e390a2235746a68559235502c62bf8d751afa18cc6b886c90fa602c46b485112642353443592250f9e366c5fb8d5c9b3706b40d9871b008e3554063803909124a2a5fbc57f1aea183c070862300764a2c9b4931b043102c607086230afe35d46be86331ae21b243e9851301611f4e2bf8d7501c20a242c28f891ab902c60d68bf716661eec0d68429016201246a647bb897202ac6a6457781c24b0c2bb828d051216146a68d5d0fa61f543dd881b1b163b446c08d9b0ece17ec73d871f0a2635a2768c57f1aea362c01981af0e8a1d2c6c28d65266648548f98d591aaa060417480f91da11566013804b0ab13d0e013804d04320ba46aa4035895e00d22bbd2c51aaa15dc6b28d8b0afe35d407081af0bba0fe43c98767062e3604236860d1ad200e47a182491ab915de2bf8d7501c206bc3a58d811b16177492d8577062d4b162bf8d7501c248546b2874b1b02145c92d8d8aa58715fc6ba80e10c12189431386231ad235746c0803b1e8635543a58d65242b068c6c591f3835a06bc1fc92d09c7300ec7a18d55035a48943e7936920fa086427c92cf1ac9366e07086230ece1a8c3508269051212242578d5d1cbe35a244fc53727dd15662ac8d548dab1d1436a8d8090eb21d411340359ad212242598e27006a35322c2c57f1aea0384134828d051235346ae803310bd15fe070861b0dd215fc32191f301c21ba42bf86430ce248546b682431ac2019c9628e388aff227c2bf8645242a35b41218d6100ce0384374861b036606bc334843d04a2359471c9373052a356403880de8aff227c12192151b3636146b08d6d0afe0e341c985851ab20cfc29e831b0a42331a44fcd7d242a35b41218d610c82019c07086e90c36354414c889f0bca10f43f08825086219a4322872d1b094a5618781cd839a2d4a939c0e1008a274a92cc07514c1485607086e90c36119ca054e5f8c32397a813c339204d46ae0d681b3052202fa72fc03b1cbd4096033889e9e8715641748de69b8337043514e7b8076186483f9369091213e49ad4e77807618649474e71a48a0382736c0192585397e94a9215251d394e71e81931c834d1c3ea4e398c8249ca711ce230886113471c4e239c3e111c7114e3d8c324092715c18124b1389e307929488b311649ff4e138ece37ae1fc878a9bab012425c80c69b831d9c6c54dab81c63532156c6d70559274e0d681b313a5193e0269348855b193c15693169b1f039c0768d8e8aef153c2bb4d799c7a110c71349d3851a02fa4e3c93d03be241a488c9c703be07b448849c791f207844e3494d926623ac0fc894c921f243c0ee894a90ab0a649b68b58904f1ba430d86a48aef06bc0d692da88c706c40d985fd0bfe0092070c463104e394c6d58d791c82016c4e98e2b01c237ac01d8463087a06b40d78577010621544138e530bba39ea2bbc0e11bd6118c4138e5308f2397c6bc8e410c6a274c7158619007610f41c285770f5a4d1491287cf10da4da494a82190cbe13e424482dd0e261b0c73884e90e4617749134d9b80e229826bcc463104e118472940e19b3601046bc8009008e03826cdc463104e394c6cd8dab88f635e26cdc0ed283e366a4e9c8271ca611b4231c8271ca6118c0048e131c564fac4e98dab00ea01a40388e411af237542248e5f08de187c3dc93771b364eec6e08e71049a00a427c80f9030a37ac08bc61705d2045a4e9ce131c56209c72989d301c6366a709c1af062e118c0048019104e394c1c683931cda35e422784431cbe3904323942700f21bcc12891c51c260cd473887470cd239dc2f687d69cdb118c0378e4108825032231c4631b3629840718daa9c0318a4a01446388c6397c4138e53035e274c7158e01007a35e422783169c03118c72f88271ca646ac7208f431cda18cc20389d31c56) (q (ReplayFast.packedGroup 6 0x17cc3514f5182da059c0124f4d9e9a3d443a58f649e9b1d1c3a28f4ca8d7002406c543da87a3432a34c3e324bd519e37f92050e3d51964258522a8c713d42c5531b877e04bc98d5461815e1a1c2cb9088a8bf088c19a4e6f8d0a1abc73753af8b7e1cd43e984f1028e4ebaa2ed1ad2061516e3978e74a8b30bfc3158302a8af01e40bd5389906220f424b856b09f94a2e1f393889f730b447dc462f8c5e4a2a3b2c59d0d061d92a2ac3b12061514e057868904e935d66ba838927f95146383875ea89f3d241ce47fb807e04da3f6c5b10d2a1dca18ac3db0fda0c5218ec3d3234e1fec18e86dca37b1abc1ed91bd1b3551362478d6ca8970f6c35782a0a8930f8c8d9462f876235a4992862ea88f194439d54458e6213c40a68526a887194c39d544185921e223ccc799010550fe2b2883d0a0150f617c8b1aa87702848515439858a1e42844c4d107b61abc84454378cb2095aa1ac5b516360be43b9543380b24a7aa18c5b523720a343b9542f82c24ee2a16c3d310c550ae2fb85fd0d6d50a61f183faa84f0e241fd54238af602cc0524f938e5e44427bbcf9306263ddaa10c72d19a1507e2208f02a83b0b4419a541989a2126aa0ac1d700e246caa09c3bd025e02e40e05411911e503e8d387d2a81b4bb40e9540b8e3e0c02a04c03d0125501e322873aa80701a497653ff89ae4fb632e86d0a7d7033c0a28f80a7ab13dc2c553a387b64d629a4c6af0d06134484c91b10d9e16dc1b8887723661fb49a442f185e20e729cec06b02f54e66006817aa71305b49cc537d8b7e366a9b6c17b26b70b4c07e82fea693032c1505347874e1d8218ec31d0ef14cd60968304a66319f413b531b843e0bfa98bc38b05254b3e09482fea58b1a543b852c3833e075a94ac65d0da5474e2b7939c99f30efc7c88c7d23a615bc2c687610e0e35d467c838925290c5618a829c83a3056c0e842738d0a096c13952bf8336075a279c15509e50c761bd829706394a568d9804725d14a2e7c88cdea413034c9044e758e1a39d2938cc7d24bf46cc04c90a2a4b71c7c1815231823e04bc0124d1f8c7a347a90ac16f03ad46d624190a29cf73ae45f78e7b2369484e1a58b7ea413034401251f38d0a2fba8eecbb91d722e728ecc2d3004947267c48cee9acb16cc1df8d65109e467c40a8427023e00928dacd1f27a22ff2240c4810906099a8d7d19f2356071a1e7c3cf07962dfa8d5c045018544160e3919f008a4ba239fc5ed0bd21cfa851c1d7236601c406c507f809210a2837c01b02f539ee2cc91dc92db16bc4b6462f8d1239ea20ec41d0c5d40a606591b29f730f9c1ce4f89877e35927a1c68309a246bc75c4ed18b0212ea75cc68327d939ee05782769ce30efc8cf49e38de6278a71cc3db236921ce26b88729c4f01147dc474f87ae1d3a70fc43f103100c622280309c271bac7094de18c6e5052619c409186537562c785009b8316ec88245e3888a178a0a7c063029d109e005842684f318a413c4d9b87b64e8a6c2c5b923c5017630b805c9b03016c8374d7d8b624822058c0b1280d35d61df93309ae30f1499a466b820619aa3e9c3d70fa506fe03981be9adb00ec83f45e580ce1792054c06b015135a61d893d49acb16bc81447dd809a1f72433c4072425019603288669ac30f8c9564d5d874e4762427c1ad109d20560d788149ab30ee40e242918c4e0a42231c2f308c51166314845886fb0eec1be4d0d8b6a34326aac4772711353603d927099fb013c8e44bf787c6491a4cbc1c727a6030a4b6d19f038e0264098489f878204b438e83028fc708b498547d38b7e3ae213cc4210b6609e23ddc3c326f90c568d3877d0ef215a418a86dc8f2f171c3c385de8dab05741f383348cb746cc18b463d874e40c22c2c5f5234515fe27584bc8ab31a7c3b84291808e0a4411044b5894e12d42c5451b80f6116c29a9270847308e40eb446381fe462a22cc04d0a35106e03580fd032e05ea0e6c5dd0f1102c6224844f1c3d018607081ad03660a346ea405d85d20862013c0e1004e1bac6c5403585ba1c8a018c0670bc5009e02e857f1aea03840138009282200c42f985e90c6200d4306865b1b021f4c6e0403580ba15fc6ba80e1004e0024a088d6d006217dc03080351ae2366c6be864b1b0a1b546c5406180a618c4058402780ba35b401885e90afe35d407081b1070a0e4c0d9863d004e0184a03844124be012402684af1bc235346aa940308b23602030c031004e01746b680610c6200d4058c821257d00d601885f30bd215fc6ba80e1244a1f3c01a85850d49009e6b8805d1ada15fc6ba844500c200c4013863c80c3019c0308d6128263542013c02700ba35b401885f30bd218c42bf8d7501c206b495f8821244a1f3c2c286a50912389c6b48de1009a106c20f86110432355458c811319f9025e9128e2680bb00c402e864d1afa0e343288d850caa35841cb839300ea01e46a882b51ab20cfc14c831b182d017601886510caa227c018864d071a19446c286550726356419f805d14c2354202ecd61063635f41cb838d035e032c14c82b5039900c62bf8d751ce235f4058843d006235a4a02940f07fa0c246a890a31ab215646ae820500761eec3f1805d087214d42318d8480bb01742bf8d750c6603840d681b3001201ec9188d611aaa0a6407c82270fb61f3c3cb8585012e) (ReplayFast.packedGroup 6 0xd842b4cc27195a0d041b38c710ad24d3a139cd3b04e60adc4484a4183ea2cc2448c27301ba52943f181f516624694a3d84e922e51f8e0de8ce884e706f41398ce903d22e9a366c5b3024653220abc1570fc50b7e16f81f503d22b2a16fcb1503ba2e3a139c1bd05460b7c1f4924704e633a40fa83a71662332469983d30fa647ec67c43d387a2332469994cb062b2e143e9427385be06f4151937f238e03442b78ce903ea2cc45049473070246bc108827285bf06f416542a3837a4bc2139c38105ae213c90441bd85860b7c1b483d305be34e40de8c07177607741ee8b3d07720bd41fd83e118ae1abc12d80cf05421fc4452949e837b0f4c16f8d39037a2d340ee83dd0b862b741dc8d5907f62ff41f08bc30d5e033c6cd88a1114a46b43f890d505422f341b88f9125c239ea0dec3d305be34e413981bd05460f849fe83fb16de0ee436642a38d0a0ec444883b91ab20fec1c48a41062a30440928c7d1aea0bfc053945104260a8a520cc63183a333c7c89461198522461d886d5062a1de658481dd16fd06f61398d3907620f4c16f82bd1e4a06f46ac8779062a2d7c625938d21a91de65bf8c1d294e033c44841bd876206f418a86d484e70f4c16f83df05ea4ff41dc827316de1b360ee8af685474c9413a427385be0bd41dc8d390d0a0f4c15e86d50d5e0f6c1518273114221e43bc87490d991b565af81dd15d10f4e16f83690daa0b7c1f193fd17ee34e41fd839f077229046038c9f167a33546a381a907a60af462b43d384b60f4a520c3e307f60ee436a82df27fa2fdc69c8a4118c6326c5e6887715ed290669c83e307f60ee41cf86d505be2fdc15e8a4115ba2f0c60091f926f929060de831515d2314443bd411075d06f63428f251612307405585a104b606f415146d585be0f8c9fe835f02ba0bd49bf838107721b54a39807301ba529406c82410016006c0d3813d0a9e51d4275917285bf0b7c96b4863829a48ea405cb6f03c62a023f7cb5f03c629da3f2cb7f03c62a32176cb3103de2a9a16fc3e31a720b7c1fa8bcd193e0bb41d883b928520af41ae8c11062a318a1fac36327d10bb654081ef15ed0b7e69c82df077250a415e824f06820d7479282ed180e315c66a949f0752096c35782cf114a22a440587f11b12039c15042ed87720eb41fa8bc3183a29dc34282cf26961c3c9f18c4b0ff216bc92782ec87eb0f8c9a483f50e1e218a18ac6af0d0a096c18a87e510ee4f6407886ce87eb2f5c661825b0e1e4864053946c85bf0f8c69c8ab323d60b7c7a383f51a7253445598685075a0af490a86af0546096c1a283151482223c1d742df956634e4a68868507c60d7415e921507b6096c15182730fdd0a8e15182df220d534653381ef15b947ae1fd82bd06820d748f5921495672acc0f78b3ca42b2ba40f78a76a3d70eb47a391eb15ba53443af51eb83de47aa7a3cb0903de2a323e1c5c9242906f60d487c31e8e06f2a68c569111d1dfe1eb877ea99f1c3464a475f8d0a1d7aa66c3a105d935763428d5ca99732341a18cc8a99302ec0e154c7a7a64822a62c28d0595530e1d38762a983185c9474569875a0c768d3831d0ad239e2a5fd47928114a8632892a0a36b15ec8da479b84b60ea43cd475f8e1e1d7aa5ec47b27894d962fa9364a8df35c416548638e5e218aa27c34505d94b56005801b0275483658d93d3027547ce6828d0d078e1d540d683e3285246e458d835d08c60af4161944e8ce30f7c1ae83fa84e71a141d891ad04e6158c3b142dfa41a19c496a427384b60ec4911879b05be09ca602cc051a52301c3438d48980b301434191f2980b51bc6024559878a1562a5dc3c5073952e611683610da9105e2d584c3082e1302a2fc01d002e03521bdc7310ea10a6e1bd82cd28be0a6aa5bc01b002a036220bc41709d552d63898d40a92f52d4a4b8c70a96b0d3c1a38caca9670b6419b42eb859e0baaa58c465012552be923873ca95b17e42ff86b6a957006c00680c0a953006c060534b8e2a1664088934aa94f335486a8cce8eff16fc3bf431d859e0c72a52cc430d5e34e28f5c3ab03522a3416791eb063a223aa51c1472475528616b8338863b1cbc18e549f98ae3354a168d48a93b1a543b54d7d880a10249678d7c8e230d3c5c747098e121c442f3549b8c8e181aa4cc4f109fd525e1a58c629e8f0b8c1708f4704e11f0e1d487c2a92b1bfc9ca873a90c73e3443150298cfa1a1c3b88b268fdf22843f786af1b360a842db90289e4b0f6c1eb8c1c8fc70b5c3f147c585620b2a1e9c3d30d5e16fc79247c38f861f1436e87eb29270dec16f8270a4770f5c39a92dd0fa50a96311923a84530a9411442a38d5e443214fc2a306ee0a7aa48d1fb26b1523e2f48720a91b1874390548b80d20362a44c7ed0f21521e1e0943d07f550863979420a90b1bc43c845118a220c1a9ccd4792732030aa41c611043152061d18276a8ff002409b547d809a0bfaa3dd2f71a7151e6009800901854b3e00f8011017d087e10f92cea8ef0f0438e85ad0ee551d669c84d71a0151ce9bf82ab0da90d266648ce906922a9a6b6c43d1ad939ee73d8d26a8e30b043c4546f8d12349a293c55f0a4d4ee61268304a677098c05a933a84db09b43af488982da4ee23ffc7ff111151b61d8868510fe4c943af530b8c4e1a8a3bfc7350efd0ace159930a9ecb))))) (q (q (q (ReplayFast.packedGroup 6 0x10b40c687e1268a373e07680830e9636840158e85050e1c6c6e24dbb849609ac1268395071e0cd432b8dbb061e356c6e9873d1ba211242f486310eae1d5428f842f104248943a58dd70e3e144c27c8dcf0c1e4e3a6ddc631049a092c94f87df0fc24cbc9a288250e7a147ca8d8e3f1ba235bc22e818d1b764d5421e844f2a323882a8dc24b085e10f46ab84491ba6539c22e8a9b0a2a36fa6abc43d049635dc6ad844108ba35ac6ab95198a2a2a6aa8bc72d1835545671b84431b19544e6c38e49088638caa88cd631bf6110c6fc49a78e5a269a43ecdf71b9a383443e8e1aa80f1d5ca03550f8a2e1c7aa85d50b1c3654363a58e84aa171d24a7455098e92383aa83c7491c15541631687dcaa0738743a48e90aa0314dc18654ffa9fe11142258e20a9ff38ec2208e24a9fb1cec70354fb8e923922a7cc64d0d8153de2f48738a9eb192c36054f38eb21d5c10584050c5a181aa78c62b29df1d1c73254ed8e963812a75c6350c6e37eaa74c7451c31539e71f8e29088635da717c60f0c1a38baa51c3bb294553962eb8150a9c704dc9fe813ca6c30ee40e048758b564d8428e47b78c6e21d23cec1d7062d17862e383e303ad045607c8187006e04543db879d0d7a1f542f08218a9c30e4c1c68334a9bf0b8c172901aa9bb1afc43054db80d2024a95dc6412575536631c8794a9af0ba47ee421b8076086aa6ac5ab0985534e0fb8acca8ff0054a3f54d1876a4f541fd47c387c61f0aa51c7850edd482e16794a28ec30b441ad920a86e71c342ce84f10b724f7442b8859107a46b427e87610eba0dcc2468808a99f1e9442e54cb87761e0c96254c98c8e4cdaa63c3a1296b0d3c58a507b8d1e41eaa53c69b0e321dca96fc25b25be366a9ded0d50e2a4ef2a4fc3dd039d50c61e29430a88b1704a224427835a109a59ec3d51679055e1b0815689e70ee4a14411d823a13ca02ec03700b951ee0168002a7e7169c9f94f8580e23e129d4c5bf27513dd60388f74982b0f4460a41e183c223ac0f988b283c307840f388aca81714dca05547587621d82a36c01b026d51ae39c833aa8bf026c1ce53498c3e4d22a2cd3ad16f95146485870d1239513e28983029d3f03cc0758e9ea8233c640738fb0a61301dc984540b80f210e2837c013001202fa33dc4b920dd0996132867aa7d33b842208ee2a7c7438422190e6a7b30f043b953d78b764ed29eac38906fe0c029e0c01b001a030a9c8c101026d2e161008b84a71b16d43b9441988fe101420c86069f7306bc7dc43bd877a0a1c17e81c0a69f48c48cf534980924eea978c5910b1e3372977c5910b1e30e2973c5b5237202644cb52d78b76127a92dc61f2775493e17c87eca42b16542c8858f164547e63978b0693e316442c789f0825f0efc097804903810b4e169839505aa4f528f5c5b309754776105820d04ad08e632993d70471476602184248a1f164c2ca8591165514262878508a20f20f427e507f8c4a1082837c62520fd40a61d283a3074e2b827c9c1f715f93dce21c8f498bea13da7a3c07100e65072792c5930b22338a749c3bf035a47c48ec839c9cf717d42f4871e9ca7082c10886030be2502a6c4c5930b22163c6914d758b9a29326a3c3030dfe516492d4d1f874e39d267cc5b90a45333e009906e970b07f44604b3d8b8205340e74b1587a22e149ac4add8c0217bc39247e7a7b21f9c6cd45278a4e483a565cd0d27223412559cd9b23f63ae2546c2cf0f35295e0f48b6e9483058411b833a91230714392480b8c561c823fcc7f9296a327a3fcc70f299d1fbe0178e528fd316bc0e340d5a8be035430347e58c4e08823f1d0f5206a148487247798172048c0e047118e2203c40798e928e233d2c0768ee48dab002ca3543d38016002406b40d59cda007c06a42ed95ee07d46384273868e443a0dec1bd0ef235c40de87792372029c36a8b1b0212341433e8d0d0e0e2c7417681e904e60b2c1e98b4d16de1c449e343d3963a0f1c0d6875507d247c49238a0917ea15a41d183d28ef3290417646d5a5de0bb22b4cb1b0232531c9bf42ed99d209ce1618272854303640e94273857a06f417691b91a1a0eec13982f51636118c68281ad0eaa3d241ce83f1037a0eec13982f51e4a0bb48f991b9014e341433e8d0d163a356469c8569272a4f0436a8bcd0542304236ac3471f2515a65eb8c1d18c62dfc357825b07523dca176c1bd04e634e417682bd077615a43f182f50ef21b54150c25b0d5e0f5c15047e38cfa40a4343877103ba2e722b4cadd03ba2d32176c1bd077609cc1f182a386d20fea139c1bd04e635c41764273837a34e417682bd2372029c58d81091a0a19f46868707054650f48f987ef25ce202c1ed827306ba1f92151c3bb07f60f241f183df07c21fbc96d87e50d5e34146b8867d25ce096c150d42d114a1fc43d282a101d61b3a139c25b059e0ea496c93d903561fa452b87f9289d06f669d8273068206f41518a4d05be1f8c0f483d1074e2ee41f78811235a47748d28f91169a35745b742a384e60d0469c82a307d21f8c0fa81fb07a20e9c1f78811235a3ae45538b311a2e491c7c8836107a50a8e0de82731a720d042b481f507a20e9c1f78811235a3ae459882a30596469491f8d1e8ad306f41398d39184e0f6c1658891234a337c2ce934907ce15a41514891837a09cc93d8b150b42) (ReplayFast.packedGroup 6 0x9ac2fb85e9032619443258dd71cc638fc1258047050e088417e8da9204a10f422394e70d56394217ec287008e0e1c2ba820b00e202649a793128327042c1268dff08ba10bc1c78395066e399c18893930fbe20040c982c91cd61bd43a08e510eae1d543a38e650e3e15342a585130df2113471441938eae1d543a38e6b1cca1e2c40582fd07da0b746df819306a91ece3968e908df34a6c543834b151d1ad639684bba5ca4aea22ec10b049609346bb42898a721ce210ec7590eae101ca4d410b885e09ac12582890216358c10e8d6a8737011c14392e8843b092c10e8d6f0a6e21f43ab845c843b18dc12584410e92361c10e93210e96364c6c185390d6a35fa10ec44100ce20620e6c0fd033605ea085c289085e09ac3ab875504161d243a581cd0c561c7c40584f905fa0874085839b089e4e3c40b881d0d7a1ecc25d85390e7a1ce418586310ca250cc6fd44bb9c0e371402c81931aad0e6e3ac8587073615f42ba8e331c42101c950421d8c1e182c71b8e2d0dd61f5a085c44900b609ac144842f0e921d2c0e687570eaa202c17e821d05ba18ac38f84f9021636dc6fc802b03264abc9c7410b8892016c31a842b0e921964125857d071e12ec08586c305921bd432f874108fe21a429f854d1f0a196a085c7d7021512ee31a95030a72208c39e410b8b0e0e1c2ba87550f121e2c2e685dd0a7e152c2a683ed233e12ec06286f906160d3439e810b1b8a06dc6d046f9a3b61f7c400819506a907363ab87551c5e3a147458e050a72223402c87391cfe194472385e31cae1bd40e64289885e0a243168da529d90a266ca86f929e618b421787570eaa36e432592bd070e0e54432851119fa0b1414482871b3e370c6e5818103262a740778d909b9711249c14dc3805200ac6c84d9f8e9639fa54ec4490e96395c6e18e7308da064c3628a9c90cb18b4027851508522a6c23688650e96395a432c44910ca21a43a58e7f0d9203bc6f08d9f097239ca6dcc42f0e9254343168da58eae1d5495e4d958c5a10bc3ab8755257a092c3a58d828df318b4202824b085e1d642c3839b0afa15d410586f91ade4a8443ec7491b0d1be637c887d1c861f5c3758e4c90fb1be4217862d080a1d642c3839b0afa15d410592a110fa1f5c375950290fb1d2402a46f984d63654217887d29e618c41358dfb00b21d247248da510d21af437c929e9b4b378421e874b1536144c723487da9e61b0c3eb887d1c861b14722864b29f521f6a79862d080a1d642c3839b0afa15d410592a10c9a1d2474086c500a910be135842f1c1621f47068d9580f214dc22d924a90fb21f41268e1090fb092c6b38df7089221f46ca886510d136566f08e150fae1bac70e487d8d861f5c70a86cb1c3a383c38dc755039910be6fb824b1ace09ac38d8e0d0c82110c1268e111b2a385c8128da510fa01c4221864100b221a443686bd25223e0c9a291db085e006c6ab830b0a3e06040bd4d958c1e092c6b384430c82016498287550d861f5c70a86cb1c3a383c2ee878f057a037238dc26b04961c6c6b3487da6421b0c36287d71c291c6e07990a71c1d1176328873884d7092c3ab838f072a0cd4126826b1ace37dc7088dcd0c6e117470d887d0e36382c6dc8d95288e38326dcc75726421b0c3eb91ff1b9638526cac63700b221a443686bd25224d148ed842f028e355a38dc24b1ace0934708887d00b21d642c3839b0afa15d410584050c5a4a84706881929e6192c70b857d041610142ba87590b0e0e6c31692a11c1a013c1258d67049a384443e87570eaa365470c871b043a202a6cac6370c1a00c432f8e0f0d8a4fe470a471b99fa0e1c3aa83950e36144c6a3487d889e11247058e0d0ca253ca22ec24b04d6359c6fb80591b9a09347088387072a4d443f0934508ba21f421e844f0892382c706950519fa513c54d487d8e8a386438d8db90056427222ec24d04d638446fb8dcd26a21f6c912824b1ace0b1414482871c2a365422e8e0b10fa10f454d851329d121f63058df71b9a4d4435e88690e5218dc43e865f1b9e372e3628e1688bb00a430593e484d70934125826b1b9637446ff8dd300b218fc9c9818d0fc24d149858e29005e020c21e94e7089a39449aa82dd08ba425c65d94ee88bb00240258dbf210211729aad3930fbe2004188875506aa0fb473586f50f154c2e12687570eaa18b43a38e65257b144c38f5097849a0a1c6ebc0ed1b3137463a4826a8faf1d643aa87d69b9f1d6495e4dcb849a092c3a48d769b271d643aa86c30d8a35ec3ebc289261509ae1268395071e0cd4125875704d61f5ca238d868faf1d5c3eb94471c0d1f5e02c87d70ca2399c6ec842d031a1f849a28d571c66373c21e8a9b0a2654326abc44f212d1f5e20387590eae082c303862b1aae1f5ca864d578eae1f5c733426b849a0e541c7833504961d5c6c994f304d6544ca8894e70e8653ac28f8d571b7711242278e209aaf092c6ab8d6e84d709ac3ab8dbb0e76361a6ddcdd11b9636ea6e8c7570e7637626e5c30f031a372c430842d1c7d372e3ab87df0fc24cbc9a293550106147c01787431c6536ee3ab94fc9b27092c135824d072a0e3c19a86311b7637fc6b18dcb1bf6381c2248d930f564a449bc4d93831a112407680831b2600ac1438db70e3653b26ddc24b04d609346dd864b1cce361c6ec8e490892)) (q (ReplayFast.packedGroup 6 0x31e42dd86ad0b9d23d60fb88f49afb27b426489d698f30c1c488c4cf13d91df6a8782fe8d5b1ab442b91a70efa0f444da46e3a8561b7e2fe85f70d81102e202840b024e2442360c2c10d810c1ea158409080a0c1c36f86d723d51b7e371942a860f50ac1838c790dbe35f248ecf0125363c3a183c1f7060d1a661258002860f17f42fb8307255e470496786c104020ae447c4307923a164ca1585bb260a4c2c183867d0d3223c41d8916b0ec54c2ea1585cd0bfa17dc26f88eb03fa1b0445683e9248e154a183d42b080a12fc9678201060d4c162048405098e4abc8f592e583ee241a957c6d728554a9e26889eca5434a8495391890e8e43fa953c7450e964442950d10f23361d248c34e078646381a94dc4411e4148de48b8687120147fe4fb916c924324843428958a383102420294d4a27f343428b8b1aa13b02c473449a78e5e269a84bc407080a44a48a4844122cd420674d9025a382464a405c80b29cd3e162fe85ef0812101496784bd097e16c435148eb83ee07ac4754f8383d607f44594e9b880e101474d91f708823cce2248ef49d37101c20291131bae44fa42ec83510b93a260f288e48ab710f42ad4d7d8ab235f273fc6951a09392e0d685b323cd38d61ab83fa9b3b1e0c6828697299616d41e38d9c9c0b17bc30087211f121c7a688c7211a21379e38991e49b8f16d41e38d05258a371a63cc5b118f1371e34b89969b3b007c4cb47b38f664f8c7734a2d8f06278634b8c2e93270f1c390498f878e0722488c5af0a39205e75c8683112e20d424c47b3a7d2112422790dc8c2b1e440de43858eaa06b42da91e686471c341914307858e23e20f0d12909263d820efc2d106ae0f7c19a406580ca479c0ef84051c6a101c72581ad035e006400881e1060e152c18b84430126362a183c4051c6a06b40d78023002204dc6e384fb1286242c0ed88d283bf101403291e71c6a101c7258385035a0e340d7830703be06840d18d8b07f6110c48885418aa20c5a0efc4051c6a0e140d68393035e102c1818dc70a3a0d9427d890b1376077c4a1430780ca479c1c2876f080a38d420583071b8e147427d8a2106471c3c4c74307880a38d42038e4b035a0e3401180110342066c09e8d8b0a9e110c3ce4065872a0e1c0858065060e0c8c0858df5080a38dc2058dc90a3a3812191c10b1bea101c726838f080a06840cd81a32a2a3874172879d0a920c8a183c30703460c02032c7550bee180403285410e723a44386872d144d150603285410a8a0e1c085839509f2008c00884051c6e13ec6e4813b06021d542fb86010e1a28b447286150e760d5c0ff89cc8c2b1d541c3810b072a0c04748872f06b226a22a0c7551d021c344f44065880a38dc30a80651cfe150421e8e808a83101471b810b1bea00ec3d94065880a38dc0858df5007618541c383950816147403282dd060204cc2a0843d0f67379c6ce45418bee180440b85410a7e1ce43d989de902f101c72684051c6e1104a8a82551cd5150646288fd03e62782032c065064615047408984864717dc30087390f66264a032c10b1bea101471b8615080e39342fb8023003218041728e1d1d1210f42a08d9d0e72205c748929100ca37740bd832321563822744c7551d021c3c4f44e81880e393420280190022024ca8a4e7f821637d4011801105ba0ba409d8dc89ce710242058e891d16162a731c77b1c9349d42e74c798812101463c4e178b4e1d54204840b1c2d24ce0f181fb1265391645981e9118136ae72289069b1f038c0738e949aa33a6c0768f3294c329846c78dab1aa1391e8d286a29c8b077449e41f1936a07c44664e17835e385a721c6af12f538be7b680e31f7527de50a8e2f13ee1a244b84e2f8d061a144b24863859e218a70dc3e3246d38663aa878a9c2f171c2c54e1587d2491a706c2bf01b1236e2b7919e83c3078446d4e0b8c76408a703ca210e26266a702c4fb05d2263a6fdc75b0f111a4e2d286929bf31cb402a4dcf834a024a298c5311b9d37de2fb85ef0cd1375e227941e9ba30fa40eb4dcf8bee180439c4dcda24a177489d4dcb8bb2174c8f34dc38b72280a6ddce6d01b136e62f485f30d49063602b818c9b6f184432f418d805a063404147618e3a1d826d2c3b10d0a164c3b14da1877225b26cfd083295d253602191c2922324444a64d9d80764da2158c5a72945064e15881929b2b360c3a2845d1b0d364e3aa86f51bd5364602c87b69aaf395c3a2845d1cb112466ce849113d91c6e94886351b01194e37a871a864b1d5c32983248e671ccc9cf4cfd8eaa1e2254ece6b10fb1d147454865a5223602411c6af1a0520762be838f0cb5206640c84470886389240ccd73087e35aa377c5dd0eaa1bbc3c4480b9b7635bc2208d6a90034a9c6b984491c751f5e71f8e29087e3942345c66d0d8a1a2a37cc7491acd08ae10386fb0636179c3ec822a8c9b1d6432686e30d6d18ae15a8299182d042e11d810a8a7714e4124c7572765042e124810a88bb1d5c22e44bb8eae511a22ec6510a6a1ce2217c60f089e4e3a17ec74500a909ae2278e2483271d64a7c410b849a042c217826b0eb21d5c10582fd0326101c303862b1cca117429d873888bb1d1c7334193849a042c17e94f31bfe10bc1258e3f29ce0d5473394f103250d563ab87390e76147c18584ba85fb1174085824d1bfe) (q (ReplayFast.packedGroup 6 0xb2420480651c9616dc24883b9057a0da406384c7016228243c494290c0a07ac4908e39124918160f58952892335641dc80c70022007c8dc85b5163a030c2598add0ee5102624882c9259e0af406384c701622824204840511d62fdc6e188f503ee23c448b8e390cfa484491b45cb87b64b7a248c0b11412031c24882c9259e0da44758bf70f1217dc2f786010e72172c23c854f0e3e4a822e5c4ed2382154a298c593092745ac90743078b7638e2150c59303c345ac6d240c7854207840638065016217f42fb85ef0c02007c1838f850b660ee4725919f0a92066c15e8dbb26ea172a183c0b1141210140638307259e102425e856f003e23ac1f184198582428a183c1e1054202c450480c7299601942d983b91c96153c8ea919f131627f408481eb0b1e285449e93bd0b9213c450142a1919a02c40fe8a0883c3275c16482a11bee078474d42a1818e0b2400c8f85278a3cc20f0c0b11412134c50740c7816228240638d7d060e094c20281e1083244842039141018e3c4c22182a0883317f441383078bfa17bc18382c90d490c1e0f080c7080e10148a0912122be1104150c9d112c6004400f80c32619078606380b114120c1c00c8011003e19f420c84930a62078474d82bd01864a0c8dc88eb07c60a82298c7830ded124e16489f68833031c2fb85ef059219a20f0c96313a21a1c4f240c7880e101430286df08fe1a642fe85ef05921a943028419018e1b7c30281e10926259c008801f04de030c7ab449383c218141838011003e14c4249826f0dad124e18384052246004400f896509261b5e0618f5a8a63078436282c912e210642fe85ef0d4a18140588a090022007c06191b90dad07862fe85ef05921a9430286df22be038420c806503c245a43b491e707f243bc3a4853100a91066164860501621e2440c41e18e960fe487740c78022101400f8d0522da031c0f084191ec120662fe85ef0d4a47fa36fc011003e030c23e85fd0bde0b2435286050dbe27dc371cf5901da3c4a36fc011003e030c2fe85ef05921a9430280b1141246e436b81f711e11b5e36b81f712011b5e05781f7246e3d62349c6871c71181605889111411037e15e80d880cb15f406f84c70aea1d540588a09142a259c2dd85930b9e21648d68da528ea283c38386f500c912462fe85ef0dda1a8a06fc575080a102406f84bd016228241c3857d071e15d4967919f03d607f449e92bf1199037e3aa85fd0bde0044202801f0d52030c06f8e2d0922395206fc75501bd1066137896481bf28544f6868912cd02c62fe85ef01621e1c3c285d90ba6177416186a30d2627dc07091e71caa4a9c50740b18162175c2d485a50b4e006400f82c901be0b0c15e89f701b23eec6b08604816302c420c4385888a114477940df8bfa17bc16482c31f0a1a92058c38506fa19f415883bb1c2e1d5406f85ef0c0217448f3838d07f64ec40118019016215442a2847b02ee1b5c6da88ac8163094400c8011062e373c2038405004e02c46bc438585920e1236bc1ef03ba22ca360c8191c7635bc2268e20870b0e1406f85f70bde0064008860108321744032871f0a96471404986c111fa07bc46246c1880e1014405909d23cd106606f85df0b8e36aa1c2c5f70bde18042a3854d0aa21ce438f866900ca17442e388f9062d037e2fe85ef0772467c20c86c101be391c35040df8dae0e142e280231c2e00642f7860105624ec49ef83df02fe17dc3a180de8daf17f42f7860107c20ae49ef86a327620ac2360c3b9233e11ac2f780110c02007c3608419141e006400f80d91ac2390c00f801901b20c1c4bd893d019e3efa360c3e105724f7c06193b112161a4a20cc2c70831037e4d380de8c0b24f4067897a81bf00642fb9241003e037c183919920d63f1442a90da883306b436091e70ba211ac008801f0186171c2e28d9d0772467c2fb84090c02278c20c83f107be1d0c70292a088330044235801f018618142fe85f7080e180420293df049e106437146c188d6004400f857d058e177c27080c2860f17f42fb942b0d820c1a191d1fb27a10c1e1838a090dbe16a419186d70eb62564702806492b31b84a15432386460c1c50485c71c8a0c1c50485c712651b662cc84f102224ef236bc323060e282436c86d7139a23944f483d10a9615145108a270b7e1cb49ac88a32436478c7448141028e25644d485c7130b0f9c0eb46d7860e282436f942b0f021b5c68246d986460c1c50486df0b5250ac21e86d9070a0f1c3c085c5233e4efc3b746d9864627340fd88e486470c1c50486df0a8e15345ca8add130a1b646868323139a288451389f113350c8e19189858dbe0c1c5048b950aa215342a389ab13b626144ef89f18e5a16fc60a4323860e28242a686df172a2b742d486d90646242e2e8806580ca39ca36cc6df060e28242d481ad2856101c20286d91b960e1c40581a1233d0c8e1838a090a9a1b7c5ca8add080e1014191913b22ee10fc8ad48f9880a425c81281a525411b7ea1586df060e282427086d70d251b8e84083168dbf50ac36f89b5060e282437181fb03ea22b44808551099623f2371c307141217bc3008405138e385c0fd81f5115a24042a6855128a21c7c48588fd081e3732356c5bf0e1a0d2c8a9430784021b8c18381f711f10c1e3718b85060e102c0938b1b1c090c1e18389f10dc6) (ReplayFast.packedGroup 6 0x1ec7268449021637d401686350c2208d435a8731048a5004949928e848b09a432c8a9d0892042c6fa802d0c6a18441ff82050eaa1cc43959401104220943e7939f10da08643408db705ba39f436182a4846b1d543978cbc832708fc03c407b8022117474880790eb21d5c1c78395032601ec735864724c6187c3dc8ddd048a39b43038dc904aa382419f925d001e363418d93bb030a150c45d407b832611747488659046a01ec72e84511b1a4d5c54e407b8326042c6fa861100f637241cc87d110e21174748864d1d0610bc258842d1b4510be32c8e01153910b60858df50c2212242578e7d04de1a2a03dc10b1bea18440c985870aea1f7428a8625215239f4244807b1b46130413782170fa221c4345864d1d0501ee0c9851521521f742f4823509623974228807a846b15f41c782350f390e660858df5006e1d5c3aa821900ba0b749878e8a846b08d40c9845d1d2214dc401887c846b01e42be838f033e1e720c9c23503260e648538ddc873315f41c781410f39064e72e83331b1a0e646d183331b1a08d40858df51c6e186401d845d1d2201e411f82511c1239ac31f842d091203a45608db30d92064c741442d88ba3a4403c823f1c1218fc1288e6b046a38dc3ac8755085a123c73e828d0d52188c54e442d821637d430c803b0eaa397c67d8ac104d21b0c34286a71cf90e660778e5c8667093c03c42359c6e01e40c68e6b089e093c6c6418d84a201e203dc4371b1901e603c8e1d00f6501c74887470dee3a2a03dce1d02161d5c1c38755072a39ac3a595031d161ceca3385e90dbd01e603d818d1c9a353403c8e6b0a6a540a03cc07b031a393432a8079071e0e54936940b0671063603d818d048639aa0c6ce1d021637d42168d8d005a112430882351bba06343d687cf0bfa086211ac07b0666540a03dc30b1c3a042c6fa842d1b1a00b41c783951c120cdc19a90731c9a476c3ed87cf20fa3a2c2fe853904324dac3088e6a80f338740858df5085a3634016838f072a01ec18582350732382419a817300f239348ed87db0f9e41f4745936b0bfa520c7354399846201ea11ac38f072a0cdc03b833880f738742168d8d0eb21d5c2be8583073201ec03b8e4d1bba10bc748853d0626148465b82352a2a1124736861f1cd510be3ab944287330e64748842f09763932217c3991d22382470e87590c8210bc3f085e520460a546ee80711b660a64a7a8e82885f382432083991d2238740858df5085a36340168757103610bc745907d0f9a1af42f290231bba01c429c8db30e860a643258e82885f1d54a339377280e13e471b842f1cd50e6670480531c3a042c6fa842d1b1a00b496387db0fc21f3c412907d1d160e6403c8e4d0ed242aa1ccce1d021637d42168d8d005a382402992c70fb61f3c83e8e8b0fc24d141888399071e37740c687691c9a01d46d980e91cba19343158e828ed34ddca8a42898eae0e3c1ca8337066a191414446f782161d5c1c38755072a18743be948c8dbf4c4428b82fe8bfb042c6fa875505ba0b941718e8b098a3722216c6df04a639ac1208e090bfa38740858df5071e0e549e28dc9250a1f3435e842d1bba0674941800d008638dc2208e4d10de14dc19b817a8dbf094c73582411c1217f470e810b1bea0e1c1ca801500120214037806b1c9a377422088611c6e1f6c9bb87cf06024a146e486018a2a04ea2fec5fd0c02094c7354699807e01ac0cb80928c03042c6fa8e1d0eae0e1c3aa83950c02372417f92850f9a1af4216874b1bba3a2ca81853929ee4c42300ce1d007e4f14941806f1bba4dcc72645fd848238222fbc6a70c4a12f2202cfc71d4a060c75d41f1801a4cf200cc1252749004600885f70c0207c40d68019080a151c2d48b9515ba1ce42fe90830b8e385c4d391e71c0e3a122fec1f1003227f420280110a8e280c2fe85c30d3210140f88011172a1cb460a898a8bfb10140f88011172a151c00c8699128625244f8892a8bdf1cb460a440b8e1a4642202ca0904021a620f8d2e5141200442a38a0325ca2824483869907a200442a69359114246b44e389fd1c2e40b450a401f907e20ca00ccf89002217bc30081c51326102a008c5fd141207c42d481ad003e17dc30086df118224cc2e38e1723ce2734008854b0a8a38144dd873925562702008c5fd1412007c00c8011012610144d546df8bfa28240f885a9035a007c00c801103f639142e38e1707a2479c4728387233e042436f8093118a101620285dd1d011b7e2fe8a090a96151446988d90d831c342cc93a884eb029c13a440789a639246cd41f1803e07c44834405880e101436046d796364efc6864699803e26d22fec01f1709156e2ba857d0bbd106638693a888134b0ca14402387be008a063c35724d102c62dd8d9a803f0b0c00f40659c924eb200fc01f120e10240588a0903e62332011c35720f1007e01184090162156c5048065018e007c7c140c783fa231200fc3e30772031c00f84df235e15bc20c40658046102403280b114121a6472585fd0aa91a6605884e9018d008e01185af0772007c8d745fd8b923e0a16dc66b0739008e7c483b9081202c450480230c021a6433882db1f060ee40d680650bfa007c1f1839d057a099a34cc5af018e485c25983b9233e145c3b980b1288118169d68491a4ea4f72204c0c70162102416484e88813)))) (q (q (ReplayFast.packedGroup 6 0x15a222bc0111ac910d60089208885f00444b6442d80221eea0b7c01102dd0e66008923c86ab0044346433f80221c5a098c01102610ce600892c8827f004409f43338022181a012c01100490c961ff94d8848b18dc02c802d048a4a7c192834d01050c963088f8f0f59091602c8611005a1f6c3f087cf268a08641a88082846b49242f9848681bf1e240de40798a2a155a02dc64100ce21cc70f8db6806321943d5400580f20014018805b01be194c11a9501046a0e3c1ca83350976091419983251cb2112c7194325864a112ca8443258666541a122c235071e0e5419a84bb2a1508d61ca88010cb209149ab8043071e4a0c19a950b0eae08d439d873d0bd214fc95142358eaa1e24164874081bf016c0188659000a042c1c3857d071e15d418b865b0f3a505412b8235033a4a340e3800b01be08e68e78a8f03de2c3211ac03d2055016e1208005067e0ce419280790062016c11a853b2a15016e92186530666042c2be838f062e505411c805b1bbe1d246f9405b86aa383c6b98e3b1c4a36f402d87ee86ab03cc37c8d86867f0ce4192800502160e1c2be838f0eaa0e5419f83010a2e39ec1aa80730cb50d562be9241062e471c9d38556867f0014018832506721d54262857d071e0c5ca0a82392a150ce603c8031248609043298800864b01e401892430556194c120880110390c4e27882a58b324ef214bc04308450a260168057010508d62be838f0f3900c60188253046909ae135828917921a0c5e742898d121a14642426b990e2f443438ca0846b00c400282351ace1bdc1218d830512501c3a38d86846b00c403c800504861bbc14486f7280e08d40798e56846b08d40798e58846b1d1c0798e0e806b2e841d88b448063042c002807904d6095c2be838f006a1e746bb8035046a00c4714844d0ca63942018c38f072a00c472880e91b52146c1559026806b00d429b8d4c806b01dc106810b1bd235dc0168e110eaa38fc02d8235052e060404187ad244a1f3c83e8e65054a38a430c8035271d0a960858757070e1d541ca90870c520bfc39042979c2208d46bb82a5052d08d63298234854b042c1c3839506260a9484383010633013430042a5821637a47088387072a0bfc1524313821637a4708838726b603f4152ca7d1b7d0a5e0088d771c7e016c0858de90afa0e3c714880b0fde36fc07e80ed1b32011401280990cb509ae002826b052e09040858de91c2237fc946800d007e010c6df8e291c7a1f3435e82a5273a14e473392c700ce10d471f42a59bfe0e3c1ca830b066e476c8398e3e852f042c6f480051c220e1c1c783951ba60a5c16e830105fe421c71482410c3200ec19a8dff00c608643e686bd258e218473384bb1c7d0a5e135810b1bd20014708829705ca0b8c7328dbf007e024c01f801520410a5e13580050482374c708838f072a0cd46ff830f031629e2135c19d00f2194c2be838f03ae09ac14b8e5101d636a214bce5100d20afc97580f11b3109ae00280790ca615f41c781d70f3a09ac7148dd31ca2042c6f48e11070e15d41ca81a126ae0bfc6df919f1cca00dc17182971c7e042c6f482411bfe537483e42979ba601f4708838f0eaa0e54215886f08ae399c19c882910560c4c8d391ad16c631946338aed178e1b1c6d3426b9ba639440858de91c220e1c1c78395081a091443781a11cce0ce417f8dbf06260b8c26b8c64847f2e043428b828063039c0768da91b3200c41844225812600fc0e4417189624ba2018c5e90d55001603c8d9300f2042c19f80050c22182c1528e131bd900160028079047e09ac19f8171052e0164185810b044a00c4435886910da1f3c948934507f20c9418c8df2864b016408584bb0e7a147c95d8de3063300b410c8e2b010500c631b87550062197a112c72f02e3001419f826b00f208fc192810b0eaa05c46f78e0307f218dc02c929f0d7a1e2c43486c31b6d05c6002833f04d601e408587550c66089402c929f02e21af4001886907f21b246f0878b0dd637b214bc0f31bf9089611f8dfd01e600120b8c633253e1af443487551b6e00c63618dea800b0044127833f04d601e411f83250682042c6b98d631afe357c6a583f9040e18dc36486111b6e00c443588691ade48943e786bd06aa354c03a8399014e026421680050002018c10c885f1ab60ea413490731b0e0c641128297085e0a5497582cb02e21bac21c8d7b0bf251347ba80491ad510be65187750d620fbc9cf880f0dfa1b7218cc3a9000a081c18c82cf0e6619bc33692d8885b042c6af86371b6e21ac3e7839900ea184495987b68733042c6af87590b0e15d43aa8d4f0066085c42f8d7b04d21bac2fb86a286ab0a6402f87b6867f094419f426b84a209ac19fce51049e03cc6bb426b849e0cfc199826b08a2112c6b5426b84d635ca19fc8011b2a11446ab43338eae1d5431492bc864b0fe43708e18854b042c308860d1be10916a7f87d6846b20047288d77088e38fa01ac21909f200d20c9cc410d5e34d20c6c823185901ee322873880f301e40c68e6a80f301e41998d8c80f301e40c983251c1201ec7268635021637d42be838f005a11241aa85e90c963a0c11a94010a3e1cf4193879c846b042c6fa87590eaa208441287cf10da217c6db82690d861b143518e7c832701ec72683331b1a112474881931c1208d418586b4846b) (ReplayFast.packedGroup 6 0x180c390919103f61aec0e286ee881717c430189ad0d06102c7c484c0881717c430189b70e3e102a145c0d507d60b2c35c86fd0e861bdc4ae86850be217fc35186031cfa0a2c260cd1113010a2e007820f002e0074145873b09811bde3dd86850dee0a2c0fd88b48def17c4301895b0e421bdc1a7910f03d207ec48f88b507d2171c96147bb8be217fc35186031cfa07a40fd87bb0e42464435d854d0ddd1eee007820f002e007414584c107d222ba3a1c6fd01aa06f43a0c20113611bf606a83eb0f151ae643580d587d61ae41fb80d5057a0edc1dc85f10bfe1a8c007801d017e005c06c81d9037a38bc0fb874081ab0fac35c83b707720fdc15e85f10bfe1a8c007801d017e17e430180d50e8638ba35cc3eb0bfe17e42f887bb0dfa0af443691f10d720b0c3518829124639bc48f48298afa20a2436c3eb0bfe17c443680e105861a8a436c1af0dfa1a14161891e8dfb21b43dd81cb002e007406b820d041e1bf2436c1cb0f7617fc2fc85f10c0603544bc85ff0bf21ae406781dd11ce47c40d6886d1b59239e3578dae8f77180c2f885ff07c617e41f080d50f760fcc1f582c30d46239c491891f0d5e1a148c648e792f2033c3578fbe85170efc092828b18f923961a79396865f16c43b94329865e0ca41ce48db91b6075a470c5fb0d4923762f4842491b303e408b48d38012492a466c5930e1e2214907475386a21c3c3a9875e918f0f1c9c648c5884a4eec45bc4ad0942141c2c548b3801a00240bd468ba8ba2162140c10b0501182e305868a915b112c6eb46f9868a482a303c6f90c0d031e1ef80c68ec30f043b048918b62529a10dc619043515a62e1949e88cb12ac2b4437588ca3f4a14dc3750535115e7c8845690fb0eec9f944c5999e4e621c9c3bf09890b4e1c982d28ebf0ea43af483786de524a16fcabf05bd087e1b3821e90471d54a5d47bb8bfe17e496947ad8d5e466238bc34b16291ad638b887c87d70fac35a89b08e2f272426c83e90e2d0fae1f5820114091da61a182cf29991ad61f5801d0f761ad43d68769121d1eb63c194cb077616d44f091ae8d6b0fac3dd87ad0df2208c1f083c90b6a0eec2f8860303d607f4491894f115e16ec35784d9038a2c7484c867d0d69208e1f981bc8f5b1eec1f5890f0f761da60fb81eb11cd1c5e4bb830713911ad6392877287d700742d388ad078e0fac8bd8781258a265a1f5c6b5115a1be41f5871707da1cee1f488bc8e2f0fac35a871703f6237238bc8ad0e2e46e430183c70bf21be41f3873b0d6a0fac43285ff0d720fb43b488b710461abc88594c5286a0daa3b4c1fb0d691c5e35a83ed117a0fae35a83ed115a0f1c37c889107d60fa4a1882ca87d71ad44568b950ed21ad445683c711221c5c37c83ed07d617fc2fc86b9038a0d3c0f4894f124624fc357871306c2442238bc8ad0df20f9435a88ad172a0f1c0e287690e2e07a449f476983d2249a38bc6b5115a2e5441b83c71122169c3b9867d163604248dc80a70e2607a49e39431123d1ad635a878513611ad645683c70d6a1c5c8dc46b5915a0f1c68688910d6a1be43b483e928dd1da645e86b5915a34341e386f90b4e1d5435a846b0f760f841f888910e2e22cc2ef85c50ed2248c0f188b68ed317fc2fc86b90c061cec3d686af0ed246623d6c7ad11b922462f88603172a2242459c5f90be2003c00b88b309ba19a404991dc918316fc71c48b9856a0b2a459c5ff0be20df416186a4915b22b449c81dd120522b643587bb835e1d543dd47178f021c5a43ec87d125e08044a5487d83d607a44e1486d91e61abc489486b90be26c2434c341066d21961a9834b1175217e0fa890290ab0d3c4c64837869e0d2c4bf4829803a428a411c72f11750f2e1e59396903b0b3c9a5481982821492405d1ad0fe9200e2da898e9003164ca3a47ef8b860ea416781ab0b951f5e28384a88f871c3c4c346e18762516a35dc6e10e1e1aea3dfc44b15811eee1f183bb23e11ede0c88ea28f5b078c4a747ab912e226c3f587a729020ddc1f7479d8b8e005c00e935d03ae0fa406c477d935a07ec4634775828248ea3b4c9a10e6a27fa3a1c74103ba2554342891e8e83246434288ec8e67363c6a8472b8e561ccc7fa844d1fd11cce22184471fd51cae7548ea7087e3aaa38bc00f003a45ec96280c28dfb52b415a46f9835a1d541e391f08517003c00e80bf0516030a37bc95b0e1e25ca377c8b90e1e238235ac1ad0d691b864cc871314391b7e1bf83348d771c344c646b587be0ee48f846a989b22ea2060c0130012030216dc3e30b8e50542f08d61035e1d541dd837d0f0a0fec3df82da87ab05341a3873107aa472a181c2d106b60c0a346c599100d1a0624b856b09fd19be1f492ac8cbf4694165463787d218da32dc3a31629195638993a88ca7435491093dc8c970ee42d4843b0c96467a217d1b3282a10ba326c7130a01192e2f0862b1ac118de2e392ad0022075a147c02d00b24b3494f428185020a3c1ce408d811a021c0124635888a136c41b93268c57026402280108c1b46cc1bf81c68c0f169c2e383c7233e10ec9e992ad03ae0264008460180ea492a2fece9f2821160e024867b085218a43b945698ce60274243401180221aea29dc0111b41146e00887c2898b00449a744c180223a4a25dc0112461123e0088f5083a300440e8445d8022)) (q (ReplayFast.packedGroup 6 0x16fc2e181bb921a17c44a341b991ce26cc0dc8807035206ec2af44558cba1d320ddc3ff0e8224ea0dcc8070e5a16fc2cf81a908a61d0c2f081410dd214a42c685a1109220b40dc82db13ce238c22a84c709ae1e5c51741b98b420f8c2f083fd1b3e06ec0dc854d0336287c4f78f371fe212e41be459f8352167c403855f88060ffc20085bf0abd1ba62df86e8900f114c500473b8f0a156224cc597003f125c00f84fe88a724042a3853f07fa114c46f88c3093227bc4648455105620f439d89f9120e424c15888ff26f61c1c08485028933230c46f89010a8e14fc1fe8401100e234422a882b106222ac484846b014e125c24c859d0cfa0df450f48ab87fa1004056859f092d201e46f890107fa100c46785971156210427f81091dae23ac403890691d71cec48d48ab9186237c480854707fa1004416883508aa125c05380ad08d622aa461c8df08a624042a3853f0e860ff420089cf118627642cb88cf13ce07bc39d88fb108223f423548cf8b2e24041fe840308020df4158867d0e0e233a46fc74313aa114c26589ea88a714fc22989fa90d317143c384e10bbd114e475886b11d6241c2a38869108220b447589010a8e1d0ca6581ef07fa0ffc46188df09ae114a483c59b1202151c1fe840309fe13f408787070562238a39dc3fd08061cea475c9050b4a24042e2874311d6241c26385df0f0a1e1c4f384d7145d241e47589010b4a4dec08485f10a8e0ff448385030e0e0ac44ab81e311c5241e48085470e86210441689070f0a279c22a88e2920f16942e285df15fe284a475c9010b4a4dec08491a50a8e0ff4201859909fe210441f882d112a241c47584551195241e48085c50e86131c2ef878728aa25bc26b8960920718dc700876a909b0ff420184010b3a2132480c8e7136523f641a80a7092d2136341884c91f306a448246e988060ffc37448f58092470a479c0050b1523c626b89d491df20b422a4425a66e492c2f48009084917e61e190a10166467c05c85f891db0ff420190d50e2a4a92475c74313a911561fe83ff01021152473c8e70a8e07ec46548e7916a280246cc42120fe18a43b548d59f9e13fa469c04300de024a467c495003e13f2229c65d08a522f64698422917716a41e190a1001e467a45ac3d1115d1d0e3a183d10aa2151445781fb11ad22be20183ff0e5a4d642df946490db0d2c94c46e98dd221142924865912e20d424e48078b420ff4201870d09f91d0e40389b310ca1d0c4ab85f112361544434c1ef11c52196432886910d716841fe8403205a1c3495248698a9615440f788d090cb1d0c49d885f8be2241242ac915058e23ba414c5c70b52177a403c9b30e86201a40bc8431075201e49d87e98f0a0eec1f185e107f6067c2a282da8a53100c1ff872d0a511ae645f89b9279a23da346c5c10356100c200868d108a1ae23e1c59d13d51eee3418da68e4306ac50c85c30e411ec61fe84030e1a1664952863c8e831d0435d479d8356170420183ff0802157e403855e8e8715142a887430efa235a390c5990e411df62e0840307fe1cb43a085228e87151450085c10d721d0690d88a318b91cee386859909f91c861fe840308021c347b5856c8d73100c1ff81450a49157e42286b88a0b0ed495b422984520ad2281c5030abe141237ecc45019e2ea2147c31b051d1bde37b91310886454237bc44f08924472377c4a10f62499a374c4010806201a35dc55f0aba1ae639685228d6b1a3c19946a386960d341a38a7a8c972dd40f58cac826f0114a5481368513171c24781d68063190401882888c6f12bc83f462b8b2641849d64603878e4b9a09ac025026a04ec05987e88bff0f0c0e3400f801e18aa046c00f011917e60078636885f003c21745f1801e192a008c00f002114ee007853a8a37003c28d421d801e08721c9c00f072512ee00784ba891f003c24741d1801e074222ec00f08b9115e0078456886b003c21a416f801e05ba1ccc00f07310d560078354867f003c19f4131801e04c2216c00f085904fe007813e8667003c1994025801e0092260c0632715102e9d0876e87d715bc0eb43cb8b625272108c03711b108361ed91be841715e428e40d58de21ba4682402187821c9200ec25b2895005e8c9902522ce113c78d400f81aa0b243a08a05041626c41d3800f003a0fac1e5801707ce23542fc820d0c06084439c88691629005e00b802102f61e721e5c53f274e233c43288bb0b321c341e543eb83f626c200ec8bd001f003c5ca886a801f26c42a3800f07d6153400e43eb851607a44a2428b8c7a223c8d393b68437405462e400f87d6153435d90830a8e003c4c0899d137a083e1a385bf22a5003e007885e803b26dc42a83a7041d003e2e381af0be2180c06a85ff0bf2008400e85a90a9a15442a3800509ee162c00785df0de2086c8cf81d9057e36ea10dc1a303424772107c9b7162a285a007c00f002e008400e84e11865035650580d504170fac50840d587d603543c580d510d60fac06a828b04d217fc2f8820f041606b41e191a50d420a4c10d81bd040206f44d686831cfa1ad48f8421b8be217fc350840b074e029c106820b09820b747c48b951ca6093c3be868309a23d0c40b90b321ae3c9c01d821b03f601642278e408983102c2d4919f0be2180c39084c10d06261c3e1834f221e068c3be44c18be2) (q (ReplayFast.packedGroup 6 0x41fc314876c835306a40fb849883730f8c2e481b91c3507261e383eb04f20724401416382c61002043c087080346e405dc0b5017600921ffc61d0c36231a1fec1c506fe491a1bcc09d02dd07fe12d820c835306a4482849903fe28040fe88cb0b7607ac1bc8bf7248e0dfc0e282010b260ff420089b90b3e260c63e8f91014e0ffc2c189ae87ff133c4d743798b260ff42008201126235644a0859f12523e4463e8937014e1d020ffc1a914020de424c890503fe284c0dd81eb03fa22c20ffc379093207fc4d943eb809a421c9cd88c683ff07fc465437986f2126448281a9140216ec1f58109024e0ffc2018bf71365100e1fe840312ae25042c784ff107a21642e784cf09710ffe1f58127021216ec0d5868d13f50fae58d8a1286f3080424c41c98cf6231a0ddc5c91c360f8c8dc8b1b0373003c0eb41a9920a157c1bc81bb039206a49e6859a835306a44fa84590b6a06a41fe84011ab24dec90b8a1b02120fac0538841037220d4268849d145219f435d43eb83520ff42018109024e13fc50d41c986f227ac2af83790b7206ec1fe8401099e16448dc80a70b0506ee1f583ff0a4a06ec2dc87c307fa100410089af099e173c24f885912be20c41e18893092d06ee29283ff07d61f0c0d489f5035227140dd8a1b0b5e07243908689247e25aa390c3fd08022194a6141c98352029c05781c9078625aa292c1a9140e0ffc1f587c313d616e49b080a707fa10043a043ff87d61f0c1fe84010212049c092852507fe029c24c85b90e4227bc3a0c4cf0b051c8624c85b90f860ff420184ff107a216447685cf099e2622292c125024e06a42928127024a1c8408487c30e8208044dc47418b720ff420184ff107a216426785ce87ff049409383eb07fe1c864f7859f13110ffe092812703520ffc292c72114350ffe90b856f024e133c1ff81eb06e625021ffc3e3257d0fae0d483fd08060ffc4fc8a2b099e16e42c887410212049c50f84ff037220ec05380af108625d429283c3028208040f581c713960fac4ab4741835228ac3a093610402272a3a0c1a9145616442dc84cf07fa100c1ff8401014e125c41788430a4a050410081eb139612544ab459b8352166c50d859713e91c862cf89948dd3074424a46bb8f0634122cdc58f0b2227ba1bcc55f0b36284c35d859306f11aee0d48a2b03523e444ca859f1436356422c46b987d210d40e9459f8b3223b22cdc55f0b36167a346c3fd080610042c788d48b3735642d991d5163604243468379115e1df42c783d707b6166a346c1a907fa0ffc50d89950e260de435d88170a05167e0d484590abe060445a86b90b1e0de22cdc9a3128211744be455f8abe232a2c1c5830b9d0fae1f183ea8b07217424b455f83fa1262294c72d0dd112e649b8931299613644a841318262494a22cc8b5138910be1dc83e3085d10a61e385b50b06200c026845908521894463441b891e106a24cc1a9140d12561f183eb26f5114e6f285ce837706a43d889c483730ff42018401093106a60d4855f100d06a648284950b4a114c40385bf037606a448081b90e860ff420185f126f6042425c89350e8213fc45888ef108112e648084950b4a4dec0848453100e06e41fe8403035612e441d84fe892b114c40385bf037606a448081b90a52166c24a88ff0b5217c43a089370d1a232224ac453100e16fc48081b907fa100c39081ab092a20bc4198843107e167c2d4937b021213fa2cfc90108060ffc47488190bc112560d4890107fa100424a84970d06167a390c453100e16fc0d4890107fa100425c884d105e125424b859f8d12029c23588548b3724041fe840113f2246c23585f1014e255c24b81ab097220ba294c80703522404158870706fa19f42df81b907fa100c1ff840109fa20ec4208843097220d429281ab092a05042f0893688a706e42cc8597037606a448084f90e860ff450989eb120a0eec1588aff04f244a20ddc9010372114c3c281bb0b3e06ec48087850372157c294891a8abf06e42cd8378837724042f8855f037606e427c84530e42251a2afc1b9037614a62cc8378837724043c28453105628920d4c9010372114c0d4859b0b3206ec3c2891b144a17c441541bb837206a42cc8a13035206e42cd890512020ac438383bb035216340dc859708a61d0c1fe83ff26f60424281883b108606ec35d89f283774b144788a0c835306a44808785037213e42298379144a21ac39081ba86f3157c1bc88ae8353131c29485df0b8e16dc0dc84f908a61d0c40385570e821d4c0d4855e8ea71e744744741920206e41fe840307fe4dec1dc810905ea13fc41d88430972148c0d58735125914a60dc84530b4e16a4294859f921a21ac51245298b5223e42af44b9880610042df88088373114c3a181b90a5212e43a083b90b3e277450c8d591f12235c4c88351105a28943879153134a19c43c38a23058619743a989688b3f14a43a0859f037212e4424877d128121266ac8f891092100c1ff872d115e148c1ee8843116224a4440835127f52126415882d8f0a44fa415c77d12ad1d062cf81b908a624343be88e88b3f06e442f85298372114c473840307fe26e44df88f70b7e1cb42918843110214a44988f891306167c1e483d70c0e267c4e590830e1e22fc374c3510ea1167e4738453115e26fa294c45311ce1df44df44b988a6) (ReplayFast.packedGroup 6 0x32c234ecc6b18e631d43678c0a8d1b06bc2da91b91a0a3434232869d20e900661e180188bcf0b0c14844918f3e179a166c72f25ba4eb2148c1f7050b080458841978b5e03ec3c28d33006207dc59740318b5e0b2407d82cd1a1a16bc2da8c2f0c461aec6ac91d50e4a4e5490b829107762c6c08c803109221c0c9f88aff0176480c2a881a3034219a41fd825707c201cc14281930d1a065a381c0fb059a35c2248cd5907760bd424881bc859b16bc15e86bb0b5e1d041af83df01f616d490b93d323aa1c0c40087830f0a2c6c08c8d59006206b41dd8755105602ec012809b013a201c1ce84f7059a162c2db885f035607ac6a28c9b18a230041d485ca90bf2edc5a58b5d175a51845cd482b810a058411883350676095c03dc2d900f51d0638180fb0b5e1e0c3c285b50d7647546ac8031057a1d023f7d1af01360e743d6c46320da231c2f688e08e8312446a28c9b18a22ed460087ef19a112462dd81eb176e51645d684d909211c0e16185ae8d771aec16485ae8d7703ec2d786bb00620eec33882bd01ba1c0c0f18aa48e071cf45db86290f5a2d7235dc0fb0b5e00c43c286bb155e078c5da468d81e63a72190c015001204ea0cbc19301ba3eb2018c5af057a1d0419085af0be203ec2da83e326f61a3490b819301ba00c40098099016a50342748197105500c607d85b50b5e485c9e9874123aa1c0c400832107c64dec06e8193077610040e281810be21a340e8802526ea01d403980690aa6068c018480199760a444634031887a095c23c84732246414c8a190c91e2a00c400147038b5e03ec3aa85b507c64dec9e983bb0e8210040e291d5242e06b40598d7103a220049ba83f9286209f4039939523161c0ca35482b9f5a039c78a47418b5e17c43a04801804a03f407f940d04be208a190c0fb0b6a16bc90b937b07c606b41dd875529961e0c5168dc70c0651e41fd809b26ea0e7419092608d1b1a3469945af8b5e200467345af90d620ac07d91b910be02d42d787811b8d16be07d882b10ca16ba42fc0fb10562194303885f05952196432886b99ce07d4597486581f620ac8d291b90166339c0fd94311ae22c6c2e381af0b4e1d543b38aa5110e046424392870b164f3427b405b8076186402d485fa2f6134c58d860303364d72303c3e90c0d21769118836800f001c3f0484d8172009213bc0af0d0e09da416c72f195520663978cd2902f07ac0fb8ac880cb16ec032474387d2097c1e1877908021ae421a81d1284646ca200c1550232236a07dc0fb1a6d08ae2f6925681f703ec15e884c81f7217407d884d102e08ac20081dd174908ae07d885d0456206469a855103261d0c43d8bf290330b0c426481790ba213442f8819058e077440b481981f621343c3885d036a08ac1f182c70a9a4ff40628819105a1c8c7b7485f909a217c6298d25100a0b0c601485f90ba0ecc0c992e11a29217642682bd01f6213442e8b2f01f608ac4268d59172a1c8c5ca8d59105a036c1428fc30f0e03740c98fbc90bb17c4597484d99ce07d4673822b01f621744268b2f07a22e548d2885f057e34d242fcc8b1aba2fca426c80107a22cbc8418b950a9a213442f485d99ce07d467380fb04562cbc4008b9507a2171c841885d10be1664695485f905a4e5c292834b18c121760e28cb510ab0dfc92f484d8b32167468e482d8e1e1c3464940fb90560fb415e80fa905734cc1008ce68ef30f0c3bc46d7877220aa07dcce701f634ca359c3af0c0b4c9443f40fb83ee2cbc0f5822b1ab21b5c07d8b5d16962eb41d8825b2062205c44b92190fd6029c43f82c9176d03ee0f586d7045635640c083e30c0a16cc90c86cd1f224dec05a872324be042408c81d10b6e02ec9ba806900e601d4065882d09aa03cc6208bf31a56322c12d870d054a08347638f0b01f61acc8f4482d905a31243298c0e905b164c1ed882d06be0cec3948e628c0b0ee46ac86051057471c415937e8c0b21345f684cf0c0921361d8884d0d1220146248dc11835213668e8499198118165fd8bd50b761812424c36909e520ce05d9218905f133c34183068daf469416386d709d21e2406e819322e51ba605986e8905b322c3158cc68efb135c94a42858efa2e9213dc27b050a0e72415c56f2209206640c80af015a2b6a40ccbed01562c9240bcb5d173620145a54123824602e49b04809869a40e2115c22b1549201e3ab926a8bf316a42fc480183d22e923a1c4d719fd116622c93ba845707ec3a141a9835208aa3ccc1a90f311c260d487088bcf06a42f3479583521e52003c1a9000d1f0e065814126b9144616885108f3b0f0c1444743954a1d0c3ce47b18d0650623cec1ef165d1b3e357868309a246c4367837106da46da3a1c7430f2f078c5d2477d819e31023b6d0b721524a723a1c7430e811d4e1df82888e8717c467347419a6607f45524721886a4cea36bc4d9099e349235dc1eb03fa2952346c4d91a6919ee8fd88008c531cbc5be45af97b2181a2cfc2d128e5166e06e910a8b070d2c888455f8e1a4ce2292c70f11c913fe0119309018d134e2e3878126521b5a144c5a90876467c02283e70512026495644b99636003c8dc449d8b6a28b224cd03123f64eb222cc00d09ed102626993ec85b7171c1f183bb0f0a102416d4403a35a1d7a200c5a509c21e5a1f5c785290d09e61e285590842)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e9c1e883a70b8e121440a866f01a20e4c0b991d7092d12162428a65100a29ca242c59d0e1a4e5c242834b100a297a292c3d1074e0a2c9ac87c311520f0c2fc87a7051229cc4368a8a84732aac23285c70b4e1e048bd93290bbe155c4818525128a03144938239081e3d4a292c5a70eaa06bc9e991b90c0649dc299935c88cb4b442328f8907a21b9c358859d0a4a15aa373c781227d125e2ce93d1241e2972232d2d11282165c1e88465092e1ac2232c5a9035a1d543c0917b085246e458d8d051a1a51e408484650e0e4ea42d785c50bbe4ca40a894090dce1bdc18b456b83d2292a24bc59d25a21c3431e828b112a225c2d7883f106a151418b840f09fa140c2b58109253a029c2658496928307a452947c387a24d6445091ad0c7a4f44532437195222a9c4a08aa912761f0c1b883e914e11f0e49d83cd063e0dc41f38a8886e3171c95681d7117624fa18fc34b285a22a43d388a50fe2228c3fe872f25320dc41b7944b0f860c7a4a2c1f5147922769ac889d2931250e62e872d11461e8c22a4941954e24ec5548a91153e250453183a71d72225c3d287eb0f6a1a0c91c8a710cde134406586d30cb202bca29863f01ea084c1a0807d0556095a4a0caab12822a42497c4d1125d25061658607127f07d451d493d8e1a479249dca9103d2294249cc5970ca91ac654b81e914b51246358849082df17240b740e38b3a1a0c36780e3211124de5448735154924d646882da92671cb453a43838706098c8d7431d863a203a498c37d051a11aa497ce390aba4222496ca4f05122a1a495ca351526044c53d492995120d2c5484485890a29ba493c0af015a28ca492c6af14e1248e39888cc8f7f1cb43df49218f0647ca14ed2f50539247e0a3873523c50d661ac941c923b0d5c7a2491b969e0d145a4491984c623f241bc8370f35245e99888c6922b4bcca50813a8d1b1c1c34649138e622022488c3410e5a2332487d1a7274524365ba940f10ad241e3e9890692171f4c9d18ae292134f4c9798b1a920f4e8c5a94693893e1a4a0f3c2bd03cd127e26792fb03fa241c10081f70b762a4451d81bb093e2aaa483c01914c524163438cf6920307f452848ff969e1a245de422d845a095a47ec3e5256d23ee0578ad491f31a0c56741e783ce1a4e0fe8a9e83cf079c0f9c1fd14e1079e47c930103ce07f40f98e1b019606ec00c8693016222943f8801d0d9e29aa349cab5100a29a20f9c5bb03fa23e400c88fd0d26173455841e791f2079c2dd801911f61a4c0fb8a4283cf07cc0f388ff274e2402349c4cd0d2524062c88b331606133403248ff8b222b3426680b10b76392247ec1eb148d23ee0fb8a3291f30b2498048d383ee29123dfc5bb1c921dda3d8c687203d1eae1ed8a8c85e30bc424347738d061a1c5a84505815a02bc56842fb815a02bc56c42f18cf20e72166c3d70599045e2ce87b080c7018c08b416385f60bc20acc15902c50b8e1ef8504822b0b8c08a445f88be234a34bc3630e4518fe1d187aa8353183c3df41178c7e06a201bc037022d115e0d68456878b0f1434b8772867f0f0419f876e91ef32c49e88bd291e3043c637416f82de075a477c3a3253123b63578cea890b0d2c5364265890a0992401c2210096011c40143aba0520eac0be48eb87be38d21ffc3ff0cd10a3e31f828e91d33c6c82c8185200d10c6320843091cf1d148bb48e587be201a471c2e529ad23863a4874b22e9237e3898bb291b715bc9b748d78bda481246ac4cf1901234636a88cf87c617240d781d70a36028429948cb8bd23cfa464c1b124a1230e2c98591154109860678a50814b098405243ab875a0eac58b48bf89aa335a449c893171115c62b88ed0860f136418348b586962c2a458c58f165922be2678b209157164c2ca8b169127033c611488789aa1364681487ba74e2bf2435c043258121963a3917890bf06c4a31484d817a1a7c25f482b8786467a400c0cf187d1a4634886a3a11a231a0b9c1730d46200240ecc13068e302a0b9c6a3103905ae0b9816b004920761a9834f14f12006542835118b51e7e9918c750e1a31ba2ffc7030bfd1d0626c84cf1a310bc608582f08e4b47dc4568f33222513d605984f48def1bdc48e44f5817205ba00dc01b09ea2f12381c0b310991aee03794b08d3b133c54f468d9a1a231c34b87908bcf4eb4653452f81264a0c03481d486730e2ca0a83388973133c66d449b8b1e16445cc43fd8b9a37ea1a2c4cd0b221c343419297112a225c44c883f106a20342e785670aca126c9f08dd480330b0c00c41c18e2605a69d6872f068e3e3200cc019026b07ac1008b88803306bc2e493a70bce0f0c8d2801907d2097c8d981d701a212e40b780b9282607042ff804b0aea0a4c1ce82bb0a5e41b200cc5e7003217240dd83e303ae05a470d8bf70b9a04d41fe8344826b0f8ca0a83c301b2497c005813526c10ff62e483e303ae05a4a0a81af28260ce492f921726c215d41774345a65a13ca052c0b3014a15cc2ff4273868a207200cc20125fe49e406592470712179c1fe93a70b9208042e6801928720d9c8d2868d068208042dd869d0b761cbc9d688a3114e1e8c406827326461d42139cc6b18de133c9ee40198032173416282728d3b32946548c5b1962133c3294273a34a1e4434687230d3a1aec99182728d77304c6578ca50d9e) (ReplayFast.packedGroup 6 0x401a48dc6610cca0cca480c49902462402483c5b909b239249be49018a3e173493e8f890aa923ae1da88ea8f43469c4834499806a048c0f58ba4806b254c4a48123006a0b2424c449f8b222af42678064893307ac00c849f03ee126224fc49f1ab22c7400c83b51756201448d4499956e2b341ed892c806b07ac4a98949024600d448042138f42369201ac01906ca0ed44b08b4503ee096c5618b1d1ab2049463e8ba1006a2e640539031112e1fac138821309323d145bb49619f2225824b1c1f7159d25860fb8ac49203048c480460584b618146d2495d8d5e2ea24a9c1eb0402254a4acc0651579254e0918b88929f16542c78ac69293048c0f58b5884f747542ba8125035a0d941da83df05a209ec7a241ed984607b45ac48b183d621260fb8ab883e739243e941238402048c0f98c0d109207dc4a98ae69093212461084cf0b2222c40328c1306b6149c0fb8ae4916307dc4a48ae4909307dc424471da96e1c72424cf9115cd07ce09181f28daf17d4a47412d8d5e07fa091c12d0dae08041618c6c814b048c05281d126e90a862dc8ad315f22bec26c82a08daf25644ae894f025a22c41f181af0b9a0ee442487890eaa2c6c2da86e727a646e41fc89610dae1fba4b0c3e31162497c09683b9080235645fb85cd016a02ec0e8841b26ea01cc2a9825708f21ee446d867d060e323a4a7c12d129d257e2f4924092bb0b244ac495b87b61b02056c0ad01562f224acc12d12af080463649558e1a2bd24a7c1f715e522c609681fd14fd227e36a94da8837106c416d40326e91c7604f80248c4f07dc44d42d583ee2cb20f3c72d105904b60f3820103ee253c4a983e327fa2fdc0cb836512aa1e0c9d188a7101a16e406e88b10ec204b438e9477113e153c39e93350c4e092c16a8887047609340d395010b9e195c2c883330d1e2c82458d3a3114e20342dc889b1162173a4aac3e327fa1734a20495387c647542b7927092a3441c422494f96222c747c88f250b760f6c4a480190b5e12e43968e6292930494738856f238e2c747c8894918f9252e07980eb1e5e4d0c7e249498b763c9425c880f24f216bc2e7885710b2469c8d687d311ef23dc65241e783ee08040fe92ff03ce16ec4a4894b0d2628e451f8591099e39249d1494b8b76532c52183070162136433e88a728ee20349ee8a3c929317347c481bb0aa9230e38393a88d3b0d349d541e7a5fe0ed40fe869d03ce250451d469d81f628ec4a488c30b764e8c453880d0d3a173a4a4cf8901f60f6c2d98e7102122a8c3608aaa928f25040f3494581622cca4a0c5b326f606e40e3492d8b761abc34393f4925346945e5492787da0d4c494491f8e5e1cb466348198e5a2062481c4d9188923463988d1e91371364599486d8b2a22c2423c3c10e3a5224429480f8daa4ba23ffc1f716691d463e98ad48a4f049463e8e71017202cc2b781d103aa522c0d342eb8e1e1d444408883108646b4293426d859e0ea4408826d0fee0baa36ec3d50ffe0dea136c80f10221b748d6826c820f0e040834835801a00240bf48159dd2063c7f048038ff2443a3ddc0fd25691dfe3dd884b0efd1f1e1c5839106c20cd23e1c4f1108e51123ddc5bf123d12ee25d8b1a8dbf0e0436f431d87520c7447747a98f5206540c58ec48f533bac0c490368edb0f7449c46f78d5e310a1b7c36f0f511b9e1e385b527b6200a358d4450f8e2cf2311c72d1f1a4e8a281d395270d0c8e3fb881111dd0c561e883148253046c0948024847316d48ea93cd1a0a4fc46864117954e08e454f8503022e0b1c191846515560b04538880514c511966b087550582169c4684117953e0c8c28184650be24e9c5558aa90d0628ec6d380ad111e225c54483d70e5e469c41a877b0ace045a281ca9f07660c8c28187870a7e0b042a280db062e1db41308fa7081e2a8a281c503076511962e284650909140e54f83230c461e145548aab057a140a311c5a90ad717142ef84658a8a139a130c26114e10ece51d81dd14a10c8e1648323153d0dc61ee86c086472aa42328323155603ec0718a7114760ecc3dd888f112e469c3f585bf0e5a1dec1bb8277056e298a191c46506462aac7c485f106e20eb453f45258e1e0eb410d44d38d4e418a20cc5bf0e5a2f948f1432388ca0c8c07d84d3083217840a085bf0e5a2aac51d87bb111e210c8f18aa289a72ab4521927f156a16fc278870d0e5a422c2f0888f0282474220cc4d30b2e1064341870d0eba223c8d38c5d27460af4524441994b6077452243239dae04242f8846501f61064555850305720c8a281c0e314e1106652c8aad156a0f742cb841889a7294c0ee8a3c88cb0b0c158837d0c461e146dc86a50bf61ce415e8464892f1cb48bc44858b4e1e142ef437186e23ae2232c0dd155224947a0919886e3223c8d38a5118ba2a92191caab154a29442ce83dd18ba0c8c4508a65107a24f211cc23915210c8e191935884730dc45538a9f08ca121411c84970a7e16ba24bc3d126b222848d693d1058a07d45194465890a08e42328f89074e0f4424b888f1136469c3d393590b5e4e9c0b983ee892f16749078a7e890b08e4232893f1f1214fc2d784d3298e2a0a11cc93f0472119429285af0b52072c2a284850786467c0848aa30b3a1c3431e888f112a469c41f85030a02103c2b28e79125912162d485250b5e)) (q (ReplayFast.packedGroup 6 0xa74170803117ee4e9c1a190d5111e469c10085e68687080467642e182460b842678343186d0b862dd858f0b9e194c42b890f188d0a7601a82a50c0649e4018937f1636042408381230a0a133c61b829d197d041e15280351c2a00c408382e109e6114c15e84b888a716ec32982bd19d90b862dd858f005623542e7885710b2469c8d6935906da40c46484107806a2c6c9e9819b020d0a9622982a517ee4e9c01582010f3e19ec67642a588a600d41d081230b66163c01884f105c24dec08482a503f2311a170c4f300561c8c2e6878d0f3e308c2bd8e8707b64e8c31182e117ba1e6c4504453806a0e8409186cd0b76163c0158b1b23720f1c0848119016a02ec0e884fd006217245fb9279274e01d42cf871305961fb4a4a853d0a9213bc45f84530a01167e01a84fd00622c6c08c91b9017649e403a93a717ee172436680b503a204241e383a1024616ec2c7802b0b3e173c26382cb0d2a1fb4a4a854926ee10ca2cfc58f10ae21648d3883d27ae1ca429e84ef0c9913f658d81090742048c2c784fd0af6532c28281f9120515ee2c7871327520f6c61145058b76163c19144fd8742048c279c5bb0bdd0e86366810702aa1c840e8410787d21ae40eb8119080215e408343238646173a1bdcd0d118e1bac3d6434582120a921a1c3db1a36524486a43239bca379a16ac25b07420d0c19188ef0ed220443839223122d05a6389837a806b0b540fb8035242a08040b48b1117ee03ec0cb8b25099e0eec279416989fa080401a92150056173428f8b11164205a49bf835f02ba0d120b4c1230b3e147c09180c50e7a2b640b4890b0e5a1e0c4508f711d1a14143d588fa89fb080415e8b1083f30f6c32a41e1a98e2c4201ac86d03ee00d209ec4d903c100d616a802b0b9a00d45fb81f909fa471c9bf835f02ba15bc2bd82c10daa52dc989813d034e154c23a921c89fb532c01584fc8b3f242c45091ad21aa1ffa27ecaf3160618ac59a41f9806a2fdc0fc819701f62cec1dd84d909e70bd40328b0683f300d40fc815d06be4dfc5fb802b0b9a0eae15e83458daa52dc09e896c83f300d415e81698b72189c724890a806b07e42d78035248e0dfc9d3802b07fa0d140b4822f8c560eaa0b4c7ed0e0e05a201ac1f90b5e385401a41f980560ff42dd84f10b3e07e48e3937f02ba15bc2bd822f0756194c86a8715054a131c44a8109107e13f420684bd013202fc01e8911034d0ff61008aee8757080458b422f83f20f9c0ae85bb0d2a0ff426384f283f308bc1a284c70fa61cd445088a3235a486c3d18d8502820eac09190d50b622bac0fc8b168b631a541fe837f0fda1c1c1bdc34706f50eae263802b07d20ff433e869507561d8c3ff459f8b76189c279c5cf10ae469c39693d71621127e1a389228933366c45287f1003a2fc224bcd9b1a790a7638983470c4507e645088a9235a1e9c86a81f916160d0c47740359622048c1e88035102622a201ac94515cd00ae015829d260100ae01585910b1e16542c9858d05ba17348ea81eb006a25240918ac3159e2b1ca3b89690cfa0c1c5664035805616348ea85910b2a2c8424b82bd005616348ea82010069125e015858d23aa21b201ac5cd108e22aa015c03500564c0219fc5cf10b246b403288f683f32b840fc8be2845f16e40f98344805700ac16e822f057e048a117c035067e2c747c88f8903d616ec117820109710ff60eb896512cd0d161008f92867f00d416e8abf02460afc015c035059600d42e68791005647547c8856f067e0fa492391c70e8213a439e91790402079a19fc02b1f122c7401a81eb0b761aa4117c20117262d0c3458b8a805700d455f802b02530d6c2cf402b806a2afc1f492470e7a16bc2e6879106ce00ac3969111068a07dc45a8b16805700d455f83e9248e1cf42d785cd0f220a540c083c110a604a41fe872d0aa6066c0ce843d203a3cbc01585b10ee21a3c19f8631045e478486d43fd806a16bc2e6874109d2125a094c36707d2491c0e980d101a604a44b64035806a0a7616e82bd120100d61da82dd06ca00d414e812328520b041fe43458eb603ec1a2849903ee2cca24cc75b01f6369444c880d0b7225ca1a2c5b90ea2229c4068972853b0a740929361014e3e447c48035076a07ac16e82bd12920b241a288050c0a2e7a1a2cb4f16920d145a2429d859207ac16e82bd0932252448394d2806b0d9416e85cd006a2c7414e812328e213ca14ec03503d62c7416e82bd1292126448382c9177900d616e897712ea0ed40f58963006a1e0ca6582f503ee127c561403583d6534c01a829d0ec2256214ec1f7158d00d60f594d30b760b7401a881709e20af44a4825b12b20c2c39683db1b361abc20388a3114a486c3f8829d19f100d616e82bd006925660fb84d912b125d616e897512ef0af4091497583d607dc55b49738c4e173a3a8c1f70ea125c690f94448d170ec434585ce910b2214a3a46d38da64f7211dc23b066d1b4ea6786d292df0efc1b3896f02163d124b7c367077e0b440ab8919285e4c6c012496d8aa602440d3467b97ba19ec2f3491983662462219d1eb11b610ca0bfcc7d1f224f04a3c817e92d71cf424b4969a996211a35bc02d0431109e8ce86b6872716cc213839292cf074c0eb931323a525968e9804911b525868c491510a42417a4a9c23d060124b682c90f7030e) (q (ReplayFast.packedGroup 6 0x107e15c801e882f0d44311421597ee0852205c5b90ca5101e0e28d7487fb469400f439f820204ea16cc2d912350e663498019003d0e4e15080fa86f71cb48fc4345a0de50221a1c06b02ed0cfe26c84cf173d0c8e3768fb0863b24ac47882e9821a044458942d58cea1a8a09ec13d0246292a166c8ed18450a862dc8492853b0d3c18e42778b3224f2138c12512dd08de7c48392842b0ee44a342138b7e2faa0d8c3b9128105664a48c10827b0b744804135895a1bba083c8cf1c35006e0d8801a81a71d5c205403588da231200fc1eb05aa00d409a801f1ab2034c15e884881a70a9405886af114a1e94204802b8a9e0c5a00fc1eb020e007c01a81eb1745007e16a81eb026a0564069801f006a00ac1098b6b027a08542dc83130ca60424267937b0b662e7a09ec2130b1e007c069854901f616e409e421381a600ac09a8159003e00d45de8b73057a2d8412d8213042b152407d4213875213642c785b90a0a173c084885926f6488c2d98277174107064ae8b5882b3034c2c78035054a0b342dd813c81a70b5400f8135006a00ac0698b1b2372042408c8159042607ac1d480a70b1e1c4c2dd81c1099e2e7c05d80530a9200c42788de70e5a4ea441d8841107a0ddc8d388430fd6220c13885610a461d3410a85e2842713640158035026a007c0698159163604240e0c50502c315240184159991e13640f585bb27ba215c8d382bd0229007e01a831703d604d4164802b003e1c8c26a813501a600d40ac8713077217343c482f522ee070427686530b6615941a2919e82b313545b98b710cba084a00fc1eb026a0b2409a80d31636042401586e709aa163c01a81610b76173c42c801f107a379c018401f8b1e2c6c08491b9014e007c150871310b61e8c58d81192372135405d815900ca0da415e8085046e332c1188257067619141ff4237853a11545a98729231d058658d81092372029c00f811909aa163c5b88b690cba16ec14e806501761b4c2e7894916c619f442d823706be058446387a306761c1c394845481a707dc0f580d285ab0b2409a42cd83d6258a152c1eb29a50a8e1d893d12062320a150cb9f053a0af45ab429d8b76101c18b41c1976607045c14291868e218a09ac03502690a160f58b8884c707ac5c3422f8e260d1c36e420f8b22083c5b28b8d17222e2c2668322845b07ac5c5422183d62e4a107c5b90b7a2e32105c689120907ce1a58c66803f1644264840f03e621642e785670aca007a0f9c831107a1a020f0c83f091615b208ec361045904565b880b11291041e01a8b4681a72b1401ac0d3006a0f8c5fb80fb032e0eec1514035806a034c2a185ae81a700d40698d59279a041c65a9479038a0e041bf802b12ae047408a815d2972503208ec4cf09721cb41a788cd1a3504562dc82011e4a0cfa083c03501a607141c0811d196a0dfc0938d59279a1b341d080b50176074409181d300d2041c1b081a6820f0804676849f194d034e0fb8115115e07dc08a80d30b7200d4142810703c2143c2498b3483c3147c2d68783077630bc17a86ed12d504560fb8035022a13542a78b18822b0a4406985b9020e14c4a658b34820f0b0409140d3806a17340698107279a3564353878f09d204540f0820117c10786353811503c2133c8b682010d1233da0f0c20119c1045626c916d04020454095cbdb0d062f8a08ac4d922da1a1c26c916d04021a14671410783ee034c5998ad9050a2c8434380af125e0af457340d3806a034c6ac83a10595034e0fb810707c6034c01a802b0b9a226c15e8123236a2c0c0ae937f06be1b5498984170fca16ac2a7826309d6069c25e800304824d5c47190cb200643cc08a9054820f00ac0f083fc81a7034c01a854f0b2a16e444381f281a7034c015810707c6082c09582cf0056147c18581070b9a1e2439e85b90546127c398839f15d62cfc5708e8d0b95082e069802b057a041a095c02b0541041e11783fc81a70c2c01a81af005617343aa80d30e0e041c1f183bb041646d41518767082e41bca0681550256462ca2f81d082570f8c005841f0256428a105c02b01a61c1c15e810682570eec2a7819f09d650a43b388da820f083c1fe40d38a3e0c2c39e8035005617340698123020e07841f183bb26ea1cd48da812b11224c4c110820b04c716ac2a785150afd082e2e6854f09d6221c802800305d245d2083c0d302460c2c28f873d0282041c1f183bb112204ac1108735033617342a784eb110e067c00188e322e904ae2d5800b0256107c10590a281a716ac2e683e904c6075c0e9857901a603441cc851d083e10d408e83810ede0af43c8426382820af4083c3fd068e0b3c16640c386864e8a01ac107054a00d41708bf11a264b5c6984035854a00d40d7802b0eaa2c6c9e991b90c060f1c08c80c326fe026c13183e30539098e01a810704c60a943018b1b02124dfc09191b9014e0b52152c2630246041c01a82a5187e34c41ed862b0fea331444793a7234e4d64018434390162282152c0350d9a098c08391b9016a074415242d597e2339461f82d519890a962dd820117e2339461f825b29964dd469780cb2379098e083803500560e842dd82631b123224152849305c3133c68942a5820e00d40158d3104c70e841f481af0eaa2c6c2da845d078e04648d78263053b0e748c5837a820f00d415281070246) (ReplayFast.packedGroup 6 0x2e24003c1cf03ee3564043800703f234ba003c087000e3b5c0848d59019e17041898498800f35641d691a5000e07e469082018e1e07f62ce821a83f307ac76b4007885a014c23580a70aa2001a0fbc1cf010e0b2c1ec85a9078648fc8cf810903ee1b0467841f7a34a48fc0f680e319b907b62d483c3233e07ae0848312839f0064043808d8eb6037a043d4c7011a0b24043413d829a1cd47bf4087811a356409e8087025a073c62c8c4f16c21c4c4a185511869073e1ed808d027a021c09685b326f6042490c80a7234a35642df81eb177a2ecc0e78b5083d7033c0d583db011a04f4043812d234a317445088a3114a229c3fe87f10f920f542b4814103d6332c60483df06be0a6c3cd41eb819e00745fc412d8b664dec3c28b1f15fe036c0d0812c82971cd4a8b412d8a3e1cf418340878032023409e91a50b7e021c6a48bbb18ae301c067812c810f006436685b326f6046490c80b5004a46946ac82dd0dce052c62a8b5f18961cb4389822f18ba250c60e88a318620d7c3d18087046250dc3a6414b80320f6c2d9937b0212486405391a51ab216fc0a58baf17722d340e7cd9b0e2619541d488a10c46158c42e85ca8297006406783db18ba22943f894a5263a2fd209ec08d1ab204f476b81090296073c6278b610eda30f20e7c08d027a052c76b81091ab20f6c0e78ba112722eca0e7c08d027a052c1dc80cf039e0bd40f091a9199907863578d3c839f033c046813d02963b5c08c846b014e16a46ac83b9035a0b0c8d79105013a073c6a18bff1a461a1c49741cf85ba1c8c28f872d0e263f046d887052571052e3c28d71047104f600c808d0b7e04f46948d491776315c35784d107ba42641618c04827b00646ac8b1b021204f461d8b5f0eda312a09ec019163604241ed813d173a24e45d7413d9636042406782c3003216fc091813d1a4e04b45f74123803234fc0968bfc811b023432f812319da05263c08e7e82470064046865f234a2e3c67a8c2717be06ac1ee83c723721fb40538c5d0e0e188c45080f5a44620da046c08d19da4f3458d8429021203d48bd87810c0634346828b8911260b7428f9395270e336c67281ab0b7e13c42cb872d1bce3e940f0832281eb006458d8109171e337c3b68cee811b33b49e691b91636042408c80a7085216fc0a483dd01ea048c06791bb0d5e229c10687c904b6073c0a5808d01662f720a4cb8717162d5409ec59703f102362df818107ba03d409180cf23761abc00388a7041a10f404687c90412097406d80dd1d3a073c7d18149005e1e62091cc2112723092003c0cf0d5e46a400340f599c224e46784007819e0f742df91bb0d5e2294453820d062e1ed43f887a50f92082412e84d701ea0a7c36881cf00fe4d040a4800681873354058c0cf0d61019600c81bc80570064674401f8d1a188a00cc20103ee006400f81fd1475007e01582bd003d00ae00c8065003e07f4538802b25f21d6c10a80c301f500ae0f5813c803f4bfc00cc01f01620ae4058801f00ca07b4163889b003e00ac2c9875b003203ec15081228057007c15c801f058e07ac458875b003e006407d82a509b200aa0f6c0b100ca1d6c00f801901f648fc3bc91a503da101c091822102120c4c17085930eb6007c00c839284431ba49b041ed8162107c00f91a5016201940f581ed058e0cfa0f6c1eb003e469491f875b003203ec2dc859303da2e6420585cf16d2215c13d87a083db07ac00f923f03da2d6c41782c7176107b600f875b00320dcc07d40b180ca2c443ad801f003203ec2dc8593247e46940588743045a098c0f584cf03d902c600f91a5247e1d6c00c80fb050a048c25c80b0841f12343ae41ed8816173c22a890c8163102c672406580ca02c42e681ed059249ea0f6c065003e0b1c0328b11016302c410780b1003e0b1c67640b18b9a2c6c05881ed29961e0c1cc41eda5fe02c658d810903d6007c91f8b1d234a127400c803101621d0c5c3822d16ca133c28240b1803e0064018923f093a469458d81090162048c25c850519c902c61e281ec80cb01940588b1703fa117446940b183fa02c4555420f83fa2aaa058c5bb003e48fc8d280191b1200c4058841f0e82173c42b820f234e125c62c420f920e311a058c01f003200c48d2923f1b1233dc1108407120e30aa032c1fd041e019422e8a3a80571abc05888a50f4a1efc204802b129d01961078065057a0912183c72d0bf909160fe92fb042a29c40fe8aa916361734183867d022b1ef44634065803e0ae400f8019006246e458d81190e060ff46ac842901662c7408493d3022a02946b8841b02461d0406e807300ea091497784930a0a019460c4493803e46e458d81190e06029403993d30166074458e84539ab20d7c19d8503286109162e684e90e8209142828d2e848b02c435788a51e2a448c8a190c90f4a110c14383f90da2000c12290f0822b007c00c803103d616ec19f84530b9e215c8d38115274614145ad420f962207f45488b1b021207ac00f923f163a469400c8031041e101c9788ceb120e308a107c01f0032083c5c3439987321ef4686448b8a52220444191a70fee4f2c3bd44078e86007a1e2c3db163604241e385b5080e08b46ba858f003e00641e288c300611176161801e88ab1d0c12f83c3035a0ae45b2812506b63d1408588fc88a7164424d8d59170d)))) (q (q (ReplayFast.packedGroup 6 0x1ec5c9415783a203d40ab8cf300f701ec8dc415781ea420c38981ea829346e407a807b8dce01ea08ec5c1029101ee003851f02ae0d840fc80bb010a50bc520807b023907e60038157078e1d541f285a90a3e06b41c191af0472201c04e84f7257107ae4a1854083a30adc00341498682052207ac0f502fd06fe1a387130b7e44ca07ac0f5036b0af400341498e5a0f749f34127875a0fbc9cb856304d903d6a63802a81631a24057863f27a1007e3c98064800f001c00f8b95181a007c00380f501623b5c0848d590be22e5409383db26b21b044538b6d18be1f240678b3c824f3b5c0848d59077217c45ca82f50f0e0f6c9ac86c1114a2db464b87f1019e1b3c00e8929190502c6003801f01ea049c6ac85f1172a05245b98c67016232620a4c51f003e03d400381270e7a1cb476b837d036a04b40a486030dda06842fe412d803e0ac41be8d590be22e5409693f0836b007c49880f4824f2e5458f8c9081eb007c5ca800703a2420c07a81bf036a049c0cc41b5874e0a2c58a834b18bd03d60df8007003e07448418b9501ea06d4633817d0e2d06d600f8b95036a0b2a07ac007003e2e54648801f085a07442e390a1016650541c78015247e469428f85a9172a06b434880f4837f007c00381be83a3007c00381bf003e2e5400381c583d22daa0dfcb9518d906ae00c8bbb03d206fa00fc019000e007c0ac8b1d18fa47547c48c570ade312c0d58b5f238e30743569469184d06ae00c8b1d18ae3e24625870d23aa16347c88c3b18fa029c0d585c103d2309c0e28c1d0d621f0ca2280eb108a4e248d6820e838b0d947c48b1d024a0efc16880c39e8a020e1ef8d470475007e00f808300321d6c0e240838a3e001c04180c30e7a073c00f875b0f1a07447c8802b074e07ac04683670b0507ae29380a506820c520e8c01918c6525c63883a70629007e00c8007003e05fc58e81c58592037a0bfc0191919007e00380830186007c58e80d2803f00640df8c63193e525c18a83a3003e2f32061c019238e15bc8ea8c8c8107006400381c5010635640e88365024a030c3ad851f01be0b1c0bf896c83a300640f58c948107030c10181690105030e00c820d03d62c740618bba838b001c104875b038a0ee4a2082f4838b0064003820903f20efc092835b06063d140e28707000e07e41ed859903a252449a341d1800e0ef40e8420984120ee417a8215163a510210ac01904120ee417a8d5907b6147c5b78c9f192a1cb49ac85c1019e1e0c45188a5193a486c3f886af23c6007414f8141179a088c22942038032080a106c0190412356464a8b1d1a8108260df802d003207a458e8bba840707e41df81c5840207a40e28bae840300648e441f9803200b463841eb8032318c0588b6e83a300645ef8c7104b61c3431741bf803233d458e8c7082d300640f48b7f24262342041c019171e02c4656402d8032295a003c00702d200b2003c007010617c40df8199024e33920dfc007010600b40f58198837b4d740eb837f220906662d485c7253a21548cf4169875a52d2052c0191991023600c8cc3100a2f5a041d4c70106021e164802a81070064046802d800e020c2f8802d010e531c6154087800e020c2f89083005a0b749e681b5298e0b746128c13103a30a438985bf0e9e19742a88c1e81070064016800718ae16fc9e68c4b0bde309c04387830105021e00c8007005a315c2df93cd189617bc613872d05ba147c04394a501ba1b9c3bb80a5114630743d18168805b531c01680070be20b740cc8ced036b16a42e381ad279a46e49e9878122f620a468693cf1a090666003802d210617c4396851f0e7a0b740da865f033106d63c5854d0e461e7c8cd4199800e17c41658b1b023246e49e685a90eaa147c2e382dd035a1a4405980f5890e162c27b87012861034e00c8d3a805b531c016405380321852016c00700a600b2041c01905ba06b42da83c7279a46e46e38d0d1a0a026c9ca835501a60f8c67440538032014c1648cf480a700640298083299633a2041cb1b02124f341e385b5220a0f6c04183e30f064dd40cc83fa81070064677893919bd014e00c85b5145a33a2016c019000e072c16e851f036a06040de91fd19fa037c3c883c716364f348dc93d30802529406e80870dce029439e81cf040642d43e587af01ea20cc05a805308363ca40168553087a020a07ad1b9078e16d40d687ee814b46e49e6815d26fe0d7c0df92ed105a180c94582570f8e41ec16c8552810f00640de91fd01be0374a5283c708024f4c8dc8b1b0f2246940598703014a13a40e8841b00e6114c39e81cf1e5203cc8b84007a98e021c1648006810f2e2407a854d19ca021c0fbc5990a4903d600382c901e907b600c80cf1885073e00c942081eb00646138b8f07b206ac04383ad0e1e4d6410d88a10b3233bc65a923f014e2f7c07a8622800f021c0e7800703da2d546ac8ed703d62d6a0f6c007039e021c0f68d591dae04240fc81f7010e3b5c0848d5907ba0c4c5e0935923f61d7a0fbc1f7010d07e61b88c4c83ef46946ac83ad03f2080461c41ed800e073c04382cb247e07b46124007839e021c00381f71ab23b5c084820d04123b5c0848d59010e16fc6cd83131142100c5a442099dae04246ac8087041208364ad8bb0841346940438ed7021235641d685bf07b62acc3608b9883ef) (ReplayFast.packedGroup 6 0x123c04d8fb9073a239419492f30cd60cb41fd81150496094ca0482bd0592037400c823704ca08f42348656847b0ccc3c48719083908de35387670e5a4654885874b230104561dc83e30062001c0b681ad017251242be856f242e4dec022848f01360e74335832d0652059c3818833022e17c416481151b72491415a80190e5a3ca40ca910a822b059c0b688330be200c400380b9289215bc90b870326f60b2411b8115060508de1dc83e3006206b405c94490afa15bc90b937b008a123c04d839d065a37e20b7c815032a064475740b982da14ec01880070be21552008c3e3077206b405c944903ae040c008839d0aea4dea05cc3e3077215bc2be88c926f502ce05e806501660f8c05c816f032e001c08b8703282a15bc9bd84e9034608dc1fc82b901ba0064878423787c605bc0ca82b901ba006420d8f1483474bdc1064165a34a49ea092d1a525b50236015812505da0b841a581e9034601ec58e826d000e3e441428031011a385414d412580560cfc1a08125022e0d3c11f82d1149a49ec9458236824b00ac092801703ea0d3c10a412580560d040fa820905a2001c09283bf1f122c740188f451a8e059419d823d034d0cfe1a9802a864711dc02193ba8507231c1e382832371076e1e0876f0e0e15ac67582db03b6045c58f85511a5e2ea468c8d031a6a332c2cb840f09e22544a2241db85b606045d48d350e5a05140ed88eb1666332c0bc873d287a202200cc01929490c5600c86f6822f006408b40df8032037a189c0190c690c0e00c8c0485db0064a4b42e180320d2216cc01914cd0aee00c8bc2854b006453b42a38032315a150c0191a2d0a6e00c8c1c8523006458442858032335213dc019189509d600c8d0a84e300645ce426d80322dfa131c0191529097600c8cde848b00645e6423f80322a0211dc01917ad08e600c8c06845f00645a6422d80322fd2111c01917dd088600c8bde84370064593421580322bda107c01909b5083600c8d38841300645984203803234b2100c01915d107f600c8c4283f3006455341f78032343a0f9c01917d107ae2a5909a83a30264a1241bf8b52475401641b58eae1d6419941a380322c240fa8cac82d30064176415f80de10e203dc019058601ea0abc5a91ce1049e03a824682331a541e588db11ea474a06ac0d516da1c345b940d58e1e237a045c23f168100b600380310a8e005e00b8253002e001c018808b005a150c00c80650e461fe479680190ff21c8c07986f322ed022e00b93cd02c2022c686939501aa0ffa045c0170116231c37287908117005c0b093cd272a1bc41ff402da90a005e04581a5000e00c42a18019005a05840458341002e03d400380310e461fe4796918702324e9c92383c901da03cc7b79177038a44ec22781bf19b104661a083611e5a461c0938451089e03b48bb913b038a3dba045c0070062150c00c815f023200b400b800700621c8c3fc81b5230e525c0b481650116055c0d0853522b611142209177227607149af4157803206d40ab949682bf024408cc019005a005c00380310a86057c9d3811882bf00643fc87231e5a007c07382bf01b63f0a08cd497036900b63c680179636068c58d81a101ea00b46868d050cfa4f349ca870702c207248dc80a7163604240328e7f28f213949248119002e05a208cc0190f6633645f493c718f500b69e6816103922c6c08c80f523720f1c0038031005a4e9c93c815f0f22180c34a87ed0176525403a86f5086500b658d81a10059055e120833a805b001c01880f5163604640b093cd003200ac0e486e72372095c01680bb248605f41188156805b46e41e385b50eaa06b48d7809d02a205f43d9834f005905860038160824f006466c8be918f6343c65c83cf024d071625890b6837f00645f48c7b1a1e049c65c41b580321c8c401417d803234020b4c01919b20d3c63d4157a92e1eca07ac2c301e90526003812f8a8e00c207ac0070062151c00c807b858a1852023c019174d001e03d8007008e0b041f093fd163a2e543c4404780f62e5400382950a3e03d40a481571f2231f41f491d504e215bc8d992e9268604bc02380530d86073c39e878d129645e489e8f2f2172139430c843d0de60aac8c48d9121b5055e00c814901ea01ec5ca82dd000e06ac7c88f8904e2055c0f4820119be2f7c325870d12e235a20abc019171e05a45d7414981ea01ec5ca80070576007a07acb1d00f7001c15e80f502ae01ec00383a1038903d603d80f50292055c0da817d03d216fc0df872d276a22848d690310a9a0a8c5e541bf96e6420c0f98b14836b001c07a807b0c0e4f3458d81090aa206d20abc07b18d905260a4807b01ea16a400385f9078648fc8cf810902ae06d60f48b6916da2d9c1e8840f0b2e22720abcc6b16ca31a4637840f0b2e0f7444e41498aa203d203dc1b5000e0afc39680f50a3e01ec39e81490eb61e2c387919b0a9a1c8a0a4d4c700f61cb407a800719da181c9e68149171606fc5ba414985224f346548ccb0e26250c2a88ca280f7531c07a854d00f61d6c391878b0f3e0eb484185a90292055c5c88b8b16861cb4189859920621a144428109112e537c94e87eb04e9055e0ab81f719e1055e84181ea82930eb41e191a5233e04241898b8b03fa337203dd4c700f64f34676407b83a201ec0a48cf680f7074407a908302ae)) (q (ReplayFast.packedGroup 6 0x5f41b8854702fa0c5c1b8908319660dcc58c834b074a0fb41b0437387da05f40df837183f62a621a6c3ed00a50bee1a6872f0d3a4f9c441855d287d0a4617d8af0850b0a141488feb08a23fb2148c44f089a3ff20ddc405031606ea11ec5c7035e169c3aa85e105b60df423287850bbe0a44251823c86df14fc2114367842e09bc3e888710c150c7e19692a0863b0fe438842df876a247212ec5a9253a467ca04806903b1088e18f8c8e802f088c00b81f8844308840fa8ad8843700ac100c1f5041107b60f68046802f0834069801704020b2416f4201859208020b4c31b1ef1005e06980170419021e12e81f50435005e164816905ba021c0fa831d002d05a6164816906ce00aa0b4c02d02d10d9e0fa8b1d04110d8658a85ae84470d8411140a381460e72111c1fb005502be17d80af04450d86164820c86ab028428542b387220aca1a9c295004d0ce61f38fb903ae059c19c434f8e5a18a21a4c145028e2de219fc71316710cce0c48eae865b17b4a7b43298dae4e1a18fc70f0e26350a18ece15298e16ba138c25d03d209c2057c0af0156086a176c63b0cfd0bae0c18fe685d3063c0c48fcc85c33adc0c18eca853b0c741748aee8473323c08682388523175c29942158996135c68c4201963a00b200bc017042a08041488053058a0a7456c42c78d361ad215dc6c300a50ad682f8f21030a4042152d307054a440436590fa854b4c1c15286c921f10a96363930683cb505c56281e516210a8e234934c854314543dd429b86fe4c5a132c2650e4a22b41c242859d4e3aac2258eac83d707ac445426d82a23dca12fca9b28fa097a132c72504ca113421f8f0484cb3bdc223911484bf4e6c21191c3065d09162b99380847b171c24287e909cd08e66478111166d07f61a881fc846f2bfc2734233879a0c7a0dac34d036907f62df872d05d506d639783d70e1a1a7473a836f110106360a28c5d1096084a0a5c1e3008d04be104812d83ba011a013c2bd03fa0af4096802702962d62013c2bd004e311a096c027057a311c15e82c9058607740f18ae714e204b4097414b8b4e1d5411b4027857a0b0c5df802704721a143ad82c305920af40a5818d01b609941dc846b0ce203740da8fbb1f7e1a9c2598fb30d923edc12980f31d4106d606e83b10d0a06d40e088010b86305c2cc87f2836b0ec434292e1231a30dc25980eb22e506363ad81af0bc2171c6b0801107c6497c85194b70daa0284a71818d0d4e08ac2d281b509ba468c479418d8d0a3db480b81b715cd052e013823905860b2415e854b0eb614fc07d868502961cb406e818d231a466411580610e71052e342877d10f246b41194027857a08e401386850466225c3d2877d029508ce1d7875f15ce3e24606414b8a9630b2013c3f304720b0c16482bd004e1d6c35386850466031411e814b048a045a0a5c5c717ee471c6cf80fb0296015211ec68501b608f41228c2d022e024439942338762004411e8c2d0466154411fc1e3022d08ce0e092e116ad009e1fb83f907e608e4342875b05860b2415e8027047e06d411e8c2d0a8a03ec12f873d04da11ac76b800704f61ce42f485f30cc208cc79d828504ae0224054883301fe0cd2142c1631c4d09ee2fd8f3b11c909b615e823904cb08f461682450aa229c212fc75b0a8a03ec06d825f01220c1a12fc75b01f629c41228ed7109e097c0f181c116b61dfc5a9425f89fe2452122c1ef15cd06d62d285e10b8e497c85191b5097a3e2c11580610c4a468c0da858a847f0af411c85d5047b0ec4342877d10f246b48188c3e804f06bc06d823d185a135c2ee802680c317a47b2402781c216240d685a500c212f44e9906f007a009c711940524aa393a030c0e100c2189411f423d835e036c07085890b4a13742a88545047a17dc25e823fa546365a11ec0e1035e274c939808f03e236d4538423985920af46224237926a35820ddc4051f8e1eda0dcd0c52066148486d41b1a48a109a0d1cad70d0a2caa0b6c773168a1a145d0415991fe2e7a068cadf0f622ca205cc145028e2e02039c3030d4e068a008c0111c3617c403981590172034428d415980e600445fb81b1022e172421781bb274e17c40ac816d05920c0c353816f0372068e27481a30dc5080e0768f5881a303440fe416d86820fe403282c105360a8c13d86e10575056603985f1057207f205cc03f007a4d82059ce9501e23c4a039c0111c36032c0dd81b10be20a8406986cf041a0b1c402822c802317c4018800703f20f8c15e8031000e00440598ccf214616dc0a085f100e60292059c5f10062001c0fc8011014a00c40a383e303ae16dc2f880738e6a1be43e988a32436478c1018f8902fd004600882c100220b1c2f88031000e02e4008892126ea0f8c0eb856f242e026406c807303be12542db810902b20b6412282bb016608e20acc16d02b20a9415183a90e5a0d44387848a82db07e4069817f01671c3c20b40118be202cc8d2822d01724dd41f181d7002217c400c85b7019607fc0fe401181724dd41f181d70ade485c04c8495008a10d41538010816702e49ba83e303ae15bc90b8099092a01141dc9105016610d412f8010816717c41f181d707724dd42b79105242e52dc05941159e2a062482940b98062001c1f185f1077206b40b3816d106602e4a24856f0afa485c9bd80450e06) (q (ReplayFast.packedGroup 6 0x2bea1d8cf0d02fa446a1d7cf2722aa0a0c89a40a38146162a1d4d14f225e0a0c78f43a7800651ec01d8ef486270c4c88c82911df90c4e14f8312874b084c09c879f1fc5068ea3f81cc81a3034456c868703450cce199818f03063b0a199c3331f950e8e22d836f08710e8608781111575043659c810d073332640878afa8727092c16f40c78486031a1c8c2831de10e168768383a1be09dc872437783fa060c13a4373927e2a421b2c27722cd0ce678d82832291080616481f9010e08042f083b284030ce40fc40ab8156080219ccaa506ca0dcc5318339111e469c15c93a314e10ce611e8aab076e021c51d85a10b8e3584907902d14fe2a8c2a582b9000a0d8436a833886e708f4555808714762aa41d78087147602ac554823d1556223c44b91a70fd621fc1bb935886cb021c1d9436182f2333c1f185c72145096e250850c8403096c35941618592138c26f8201005607ec0b081168403138c01584e304010d6e04c8e0c86971f5c92d4007800e00c2191ceff04e23c3218bd127228e0a0c78c43139e1609c478b42c181ea00b400bcf91002d0aee16082ba85e721bc1794311840a18ec02f866d0fb61f6438484108607137408b42fb81b6036403885e085e7353419d42f180124eea176d18922f21b248cc42e983de078c5614037a0d6466c80e90b901f2060c01b401f83ba007a09ec1f5027907a609e81e915850b8658981e9158d0b36142827722490b060f481dd16210aee5c481f51589007e0fa8b8a803b007400f417d889e05f203fc07f02f90ace265817c8543135c0be429f889a05f214ec44b02f90a56224817c8523111c0be4285888a05f2141c44302f909de220817c84e310fc0be426188a205f2000c4450001097e17482e0845f0f0412f4213842624aa02dc44500b50476239811c84430604141405f80be0bb210ac19b0541083e1f580ce8357187c191416d841e4f620b4c5a9253a00fc8d0415982b205a47bf830f1f3905a6188816882b33ddc7ca4021a44e00843b5414d832e16bc61780fa827b2e1c0ee8b0e823b045c2a690a4816307ec16640a785e2162a040c08102f9021e08b80a709c22aa42358117014e12cc1be84dd02fa021c8d2801114a2298c55585c30d0a39e48ef877c814f029c058854502fa135c05881170a8a05f42e283710a7e029c8d28a6315562a8c32e86850b32157a058c08700621cd4008830b02f21cf4528814d20ae1f4c45387c901d62cf2053c011014e09841608aa8814f004452880870616045c00885a915520b0443480db006205e439e813c810f021c23580a707722a240588aab0f0a19c2058c01114a2170c08b91a514c60ec434287e7057a29c2057c6c104ee1c342cc836d107e4cfa043c117002216a41dc8aa90f0e21a4a658a51151223ac0188aab07be29fc1fd870f023901ce0b68158802f005c16480cf01bd005e00b8073019e0b7401581e9035609c4117808d016101ce067800701f631f493c8e15101d005e10d82c9002e0314067809100e5005e0678215002e0b240be80af018a021c04684cb09ca3d2a00bc0cf042a1b0c1a0835b06ca005c0438221016200aa10ac17d015e0314353830309da08547ac40ad815a0a42141c1ad035e07920bbc06b273a4ac40bb42658cba05f212cd395249108ee78a818f200108c60be828524ba1caa107c5a7019d07ce68281f2812f18949514001841e0c4c41c8001012d084e0c0829c83a73f8c0c78eec82d7333c45980be825f0dec0fa81e6824711fc132817c819f1d6c00e8123002e1b0c067805300224c52067c123003a293496d835325fa1d6c00b80cf163604bc1799430825f1d6c00b83c10eaa05aa067c04703c6033c16c825b025d05ae0d686c300ca0fcc1ce8259008e033c097c5c32379048e00e83c10eaa0b440918a4d25b60f7c0d68b1b23724f4c1ce8027023e09f404d8295004a099c13d82310be6077c063816b0e71048e168801d07821d540918295123204bc44484bb004e49ea097c1af0eaa048c20983c11f7200741ab927b0b6a2c6c029924f0705048e1f381af05a200743aa812306ae49ec58d82f90505048e00e812327a64c52091c75507823ee41f3801d00f646cc0e9856f091e026c0e3931480f73d1c38e401d87821d54097801d06b60f9c7dc937f02ba027c7a382b301b1007600e80270eb60bea00ec75b002e0aec18b875b002e1b0c0328197039e1cf4361937d114a1e943f888a3243616fc357836500f60a549ff817d0122153c1a58123003a0a7c109823b061e166a1a5c0cb01ce17f49378f28825f2c740974317963a04bc3ad8bf7274e0bee15d801685b7103c0bec34b02fa335a167c5070ae109d61a8872d0b7e122a0fbc3d705f507ce914813882fb0d8458c81ef153205f45fb831682fb07cc1b9817d19660b3c1a381f3062e0b6c2f0877501f505f618b81f302fa0d8458c83e305b617842a693fd01f6050463b841918fd07ce0be82c900c905f60f9878502f907ce164838519660c5c5fb80fb03e607dc2f081410fa6228c90d82130a9a34220f9c31717ee03ec1c28cb306c22c640f985e102820f5c20c8275058615345f3427586c22c649ac8419114246b41d7854d1a0d07ce1b08b1917ee0e14659820d03e621dc13a41f3858607ca1c2c17d06e7420c18b43718f0a2bfc242436186960c5c0088cd68697) (ReplayFast.packedGroup 6 0x3fc09d812909ba057616193c08217174409440ff9dae047c04080df030200440bc854b059201ec07d85a908d601f41dc80ff0b0213dc16987010602042c26e85dd24060fec3d483e1004e0e6c9f581c08217060408540ff9dae037c0c0801102f211ac02285a9077206b407f85dd07f60e3c2c582c324ed04a606f81810022042e0bc80ff81e606240ca903481bf02040c0846b1dae16a403d83b9002206b41ef854b0a8a0d741fd85d3016a0b4408f84ff065a1c1491783010216058c143858b07ee0af424040b5808a04ec48a92f3020203fc19a82490656162c154827d0cf23cea050c07b01370b2406f407b80f60b2403281491a0a46e404d84b3014202d40ae812907c200441f883710b8a05e4043812501ba036c3d4825302ea3e6c0c58f7c82eb1cf406e86fd123e0bb2094cb1b0b6a0ee43b784630a2e1d540d6820f073a0af4094415d877219c204dc07b077219c403d82c900ca052458d91b901424f042da83b9235e026c5659479010e1dbc3aa801107da06b42318175073a0fc40138517241a076c35787a902ba1514018814b8692419a092c1e3038102866b8807b86a61e143c1820d002207b418a814b0142009c02385c300f5028607a811701ea049204cc0a1013248ca0f4d2770a6504f609e81e8843f016490341ff87920ce20fad0eb022e07960ca819103163c3c7fd869920990596035832e8197079408b408d9dc63b9c13b83f2805b43fc871827721d500ae875839121c500660158011041207bc9d382010586471c9bf85b7019600b401382bd003201ee0ff822c805b0b24015c02b03f600ac046807b03ea4e9c10485af1f1200b408b81650cb60b620aed409044904a616a826680f7086c1f381af002208240f793a70402471c1af937f0afa057416883b505c604a410f807a82bb004410481ef274e08049bf835f02ba0eaa10dc21b05824c0a170c059146d029e2ee82e08147028c05343f7835a0ed41ef82d105c609f404d91ae87b707ec5c443d987b20f6a0dec5a90b8e06f21f9cee121ba0a5487043d1964207d466d432f812614fc459430f8b4a3e2a185c0590cd10b86170830b229609c48af430b853a09dc8a042e1a256445c142912084870a841874227a26e455c1418f2a82db3a947ed82831fb101fe1a88aee80cf17743c4879107760b8202cc24300b1017e1978f1480b318840b6807f0006094430f861b0c3a198c33285e900b243bc8909169218e00ec83e87cd0d7a019c21b83091f56480402f406782da01fc30d80590c3e199412983da80b3198c900805880c7437c8728253044d0166310816d00fe000c128861f0c3a19942f4860900b210dc1849085074e018c033805f1f323eb47058f7a80cf42ec865886707ed017e02f8f1521e24e4c433917080c71f6c3e7821900ce43cc85d90f11f3240d4336829900c6219c87a406785ca3c5c0738fae80b318840b682510c3e187433280590fb61f3c12983f280b309440b6861f0cca094c03380590649019e1e88ed880b3019c781914300b24e4c31d929f062e408c18583fd208d019e033886123b64b1c18583170e7e14e47608283207d0ff629c873e87ef1d1c8664339867244a21f9c003074e0c4c83e8325a1be4394113c2831dc9081e1f98f2c80ff01fc113820704a6090c76f80e71f2d089e331866509d617741298665044e17a4184807f04860c4686282831dbd089e03f861f040e090c86042078cc619947e8407f8cc6199427585dd00fd07862d282fb01420264261407f8bd2199418883090cc64a24275861b0c3a207c10384e709120944310861f0c1201fc1138253075e3bc47958f011daa3c3c336803b20fa1f343ea86bd064a206c0f085e4844f094c796407f80fa01fc1d7822707e744ec141915a844f0164304822721c6424488e907d0f9a1af496391db227a0c2c46b422780b2081c141915721d6427c31d866d20fa1f343ea86bd0f2a206c11381e1882a1c2c0f043118cca198c944861b0c3a0944310861f0c12094c1f980e71e563cb47938f0106223b521f9cea11f3e3e9c7e182830e8e3ea44338fc4862300ec18843ef833a07c60f8928287d7019c21843db87b644821e8d0bf0506430a197c3d122450b8619784ec803f007c17043dd8bb623ca1edd14105063c4a1acd05103123c4a0b6c6630cca0f6c0b6830f856634620b6c66307b6187c33285e9061e05b421b830906b203ac74c4359841a02041ac416d84a6187c310830f07b6198c332861d041a186c26380f307ba17a42f6831304a23b843a382e51dfe323c0b68d3d0e1a1ce429f8d2e87bb094c766430f8cca09c414f861b0c3e131c33183db0912188430e85e90c120c3c1ee82531d9d0c3e14f820d086e4cdc92190850a7e34bc128820d061e323c3898eed06a20d66a0d8aa8861f05b49ea83591a7a332c3868eed1dba0c3c76343dd807609441298ee306260b9483e8c8f0faa05b440d8d3d0e1a10521edc66505410f661ec827105223be21ecd117053e3c1a1ebcead050a3aa21eac3d707aa0a7c14e8ee687af437c772817d21d90f56770826121c10f46141829f22850f3e1419046879b45cc7959183052253248ab43cba0ee48d418691f487930f2413882911e010f26787829f22390c4e18991451e2e0a0c89243c5a2be0a7c78e43bd853a05f478943b795b21a24587433f867e))))) (q (q (q (ReplayFast.packedGroup 6 0x481c396831682eb05d408b820f000e091c0ea82bb038e1a9c0ba8117041e001c12381d505860aea0bac24302c60f84170907106160adc46581c701620454829825502e90f860c0824703aa006c0ac8163000a0f741f083e9051a01921f4c2c325a10f8635394bf038e46e496843dd8246425483f92c11b6a141c00580988037219c0b1801b032e10949a694c907a31cb4084401b800a056412383c900a6083c08b801b002601bc7c38151035a51fc6da401b841e091c0ac8005249217cc4658db90036071c2ff92d0879306bc13d81d700ea18041f487c102a10eae0f781fb15c90dbe7fa82771fd50d1607d85af00620dbc1a243a383ba07021cfc613042e09bc3e687d10d7a21c42f286af26a50e7613286fc87372ccc0ee8ba8869313441e8409d817e031404e8348836704a40d991ee8723336c2688cea81333e1c2c540178132005a187c30f002d0e3e1d1801683c3078400b41bd837a005a1bed22b002d0dc640f801682cb059400b41498292005a1b0c361002d0bee17d801686df1cec00b435f8f3a005a08ec11d002d021e043801682d305a400b417782ee005a1a6d22d002d0d2679e8016868f0dbc00b425d84ba005a11ec23d002d07ae0f5801686734f2400b432f8ea6005a122c245002d055e0ab80168333066400b41bf837e005a119c233002d0cae2fc80168653181c00b42898512005a18ac829002d0c0e45d8016860319bc00b42f99b3e005a177ced7002d0bb62f0801685630ac400b42e3a9ca005a16ccd61002d0b56a0d801685a72c7c00b42c186fa005a154c43b002d0a969568016850f21f400b427da106005a13dd35d002d099e94e801683b3076400b4263a656005a124c5c5002d091e2e98016845b174400b42258a9a005a10dc54b002d083e2a38016841b151400b42098b46005a0fcc551002d07b63c08016839f171c00b41cd8f0e005a0e3c785002d06c627080168347137400b417f8bbe005a0b1c5dd002d05662ec80168297175c00b413b8b52005a096c5a7002d04a62d280168217005c2d2864303610426084810b1e320a7478f410b82fa0a7c8b24109a25e3bfc130912681a70a1414a8f18819f07bc06840cb819e032c00280170bba154423d854b09ba045c09c8d8d031e3722065c017019e177400285510a8a11ec2a5847909ba045c06588eb0e7a034c6c380df83de0dea069c75501f61cb40c781891b8a068c6ec40cb822e15f41c78d8d019606540c781d7282a38746e481cd05f22a741938e90819f005c0678f89172a15d48cf81c7000a0c0c00b85dd071e1d54002847b08f236340c481951bba387400790b1153a4ab49998e90819f005c067854b0009033e00b81490aea071c8cf80450afa0e3c3aa832125e652f40eb800509ba1c8c08b908f03c6035205cc58b0a160e7a05ac70300c902ae9b18016814f410489785212229029681f904704ee413a050c1730059022e037824680cb428400b40538a7e005a023c1831ffd009e793916d0522455200ec2711d7d005e00b821a8033002c004803d0261005e16480a103f2014c00b810b04120064096401780a60af403283f90116082400b820d01ba0c540ee804717ee1cf40e7910b068e029200bc34d014205fc00b801d04c5005e05081f902fe0b0c00b8209004e029c10680ab0459029e0bf80cf01a502860f1804700a6004498c408b80ca037c3c840678142042c04381e3016a0284085808700f6042476b846b0592026c1dc8011035a0b0c15e808b04f619c41ae813b014e02e4120869904a60cec0ef85190e720ca40e0806100ce0a940c59052817303740e085dd1e29029e1648ba88117009c16180fb059205e40538129028e02e404582a1118104a639e8ecb1d92177440c82a11d81029e0bc8005057a0b0c07d80450592090412794bf29b6024c129806f01ba07040a585d30bba1cf42ab85150a1612ac053808b028e0564075905282130284085808703c60af408480a10216021c16480110252093c06e81c102c6419c0c5910c82c704a412780a10216021c08482bd059202d406e8011038217740b1905302eb062c87841298142042408580870b523b5c235809b02ea0b0c02292770b8a14fc2ee8d8d03b6217c09441db9d96062c7784175821202d4050810b010e16a4164809b27920fe40b18ec103163b920b1c0110275042605080b50216021c164801105860af40f1810902770a845d441099dae1a6423585c5008a16a404d81ad0a7e14b4979836302120e3c2c38d7307ba4f7a084c5370a5a0ee400881ad0a66027493b91af095203740e0805e816b0b0c050810900f604ec0858ed708d616a41dc8011035a0f7c15e867106ba09ec2a585d3016a13fc168832d0e721c7c2f983011e76058a084c0a10216021c0f1813b021600440bc807b01f602840438ed70212026c2a5815d02ea0d8c34b824f01aa3b1a0bac011014204ec39e810b02f201ec07d808712262de20aec147028a2e0c0578b7a82771514050410b8292028206fc07b0f11026e03d80df013503fe03a924c81bf037c0a4808681bf02042a280df010206042358ed7008a01f403d8011035a03fc085854b07f20fc42ad815d2552036c09d82a705dd057639e830701f5042e04080ff03021374085846b1dae01142a5812986c604ea085c15d08d503fe0c0808108d63b5c022854b0216) (ReplayFast.packedGroup 6 0xccc0b788b3064e37e202bc0510006015c7838f13050a3c7202bc05704c20a448a54057a2be0a548a0405180060384028805700c603040c280f7022d0616258818501da3d520c2c29501da3d8a014c0cb029608b484a804d0a2a12c42508035032e17b40148101041e13da060c14b045a03840c0818f0182425428a84b1094200a40cb4153836203de0a5822d041e089421084230bda17ac005800d090e13dc0cb40c1a0120a547fc4057800608ec02880ed08de058c7b6405182c63c9a014c04d020246849c84003800600a402881631e4e05f40b1917c80a300a400183bd078900a632380290de20c2a014d4c90492191c184925501c21ccc014852b02fe0c2c0148009032e0b1493b4029827604a4060400380a2000c07b805702a6061492190d101c20e9ca80886720b6015418d84c10fb61f7c3e7932f043a147c124852b00a612dc2548a9b20123d8c85687dd005218242f4821924920b74190421d81c208c48af860101d23ed20c2c03302a7000c895864700a20c4c001912b0c8e0c247d0805701d24482028c00302a644aca64908500a1054e2128347001249242f48053084103de7308e2d0c3e0872028c20f00a2045a02ec6bf00b9015e0018ef91e3a00ce30f94c924aa002402993ba8007000c77c80570a6e00cc84a8333071d00ce02b805315363b4c30885371d8614d402a852b049235ec07084a91d2a490c0198edb09821f6c3e7821905ba1d14791937704b1015e178851305fa3c8a001c2610442000c02b842501c208c417885151ffe0614a80905080af000c13080e10a6e015c118835880af4254199400384c203841c78231074e0eac28f80530a6a14dc54d805520a2000ca3d924300ae1844863831b09821f6c3ef87cf265e086425b815305ba3ffc07b8318875703841c7823105e2144c8b482fd90ce0bf2178d24b05e24cda1d3c20f044a0b5492582f18bd20bc21c7c117044a083c45e4231829608b42508231032e14ac1c1d24b266e00547a4422184c244840b1913480c7018c8958ef9052a445a031c22102fa09dc7834051a086062477c40478666014410d80530706011c0319009012a35547fc82711fdd018e14e82851fde018c7fc438382c6405a028c21b00a60ccc0c1838f008e0e0c82d80951aaa01421c7c16320c50e0e14e82852086018c825436f88ea0a5a023c04720a1018e037804300c50b9621582530482092c1278fd51ffa3f5c7ef83170c824d5c0219283060a4034a6d8fc905ca408c3f0882507d609ec5b5814514fd0d5613b82851fd64d5c12790030e963f7218bc317050a0a747f443179fee09c47f6421587ae3aaa01bc215006e0c5c1f4829d050a446a18bc037042a058c89e827722b900de18b821526ae00dc8ac824f0e9643a201bc317006e08541428355049e43d21aac04303164a0c82b4037862e4d5c021814b02c64a0c01b81810086024c00a81c523421fec80e818320d500de0b1822d09f214540028e8f006e18b401a4317842a0c5c0694323876209dc14a8efe81a7034c7868261228d0c5e0b1915d02c60a5479742158302453c18b8f1f05060a448979165029606240c7905d201e085428a804d01fa07148d04317a29e0c5c82e818b049e43f218bc31722ca09c4897804325050c5e0b19188846b128c11a431383620c2a166d13d22ba0a0c79742b5862e0c8c14f829122350a0614a82851d5509fe8a882611e1d026651f8099160d08ee0b183ae846308241168507032d08868a582831e3904fe096813e840b058c0a141eb8c8e0c2a0a1c14322a244740be8f0e8287050c13b82951e0102861b580a0805705cc01541978b16032e1c380ca82873c8414191308133051c0a18ac880fb4114138905880cb01f447482610569018e46e838e80a3412c13890428037006ca80805100364a0c37582432582058c091861b240e0c2c18b88cb0ece0c4c09182510e8e018a028c6eb00a2071c16186a680a31bac00d816300a2083c112819d20fe090c0cb83e1044a41fc0ce926320e60f42028c2cd022e1bac00d816304860144333804b008a000c10295010246186c90382e120e20c2c18b805f04d2019431888cb0ece0c4c15b86170df60e9c24883aa80a30b3408b80090dd6006c123815902c6001411d81eb00a2026409183d50a6e06441184099800a056412381170442002c83f8507013107ae58d882b0d4d014608b822100124b441aa81eb00a241fc312850700a6162c459866b0ce60f9c35286a104fe208a0f5c009001a07ac091940b0a6e515c6dc866b07ce0a021aac28d018908ee37582cd022e0b8483886eb0486058c11d82b701610c960c88eaa859b094c00d9501007e21ac08b86eb02c6093c12182cd070606441b742cd9ffa0644876401b8dd6006a097c12f2272461414e917481b7036c166829d04e24532166d119050a44b2157c36f1ff905d614290408263099c1aa813081b7458c16691448037006c123815902c60014121817501b60abc30d920720e20c2c465876707ba0c5c189874704a20c921d3c3a72982000a1eed2c1056e1b52157c3dd0246045c112907e81b705d4121801b048e058c435825307e21a9c30181c701b60abc1f9c1d705750fc6435801b02ea094c03493c5048605640b1882b056e036e06d889f05da083c13e812f0e7a0fa68a3916504ee449a1f0c1230c36)) (q (ReplayFast.packedGroup 6 0x24fc7c494c714fd04f609981cd002604f45528a9100a62a8c386863d112a1e8c0a993a71275054e49393ab151104f609981cd0b5e014c0fd8ce50e1a04f49d38ca7036a060c0fb413d839a4b8a099c1ed039a004c55581fb19d90136033804c825f050c10f8f2e809b052400782cf155100a609d81ad00520134055882b038605c40ec40f1801e139a03fd5010791003e0b080130362045c04080f100fe003c15f8198801f04bc00782bf0da9003e097801301e201fc06581cf035e06c400782c50379003e09d8071001e04c48e6412f80260584078807f011a004409d81cf060209ec30682a503320f9c0228163025e155c099836b02e63bc2097c0cb027606bc27a81e8811b097401f869929b609ea03fc16100261bb416486f5011a093c12582bf113e03c40e780130362045c0b0814b03aa0a940ec869907120f9c91382ff02ca01fa046c2bf0296032c0b086ed00061bd416480f1039e06bc00981b1022e02342ab82c5030a489c1b8837f03b250ec284408d82c21bb400182c9002606c408b808d058a0612046c0f1274e014c0a586f505921bb437980130362045c0b0837106fa07cc46c939506d60234a0581ba823b073ca6d809303aa00540bb40f1859203c400981b107b6045a078c013036208fa04ec053052d025e389870f1a6101fe39181ef03f601fa04ad365111901fe03f83a4803f007c7af8e96803f03c40768f188027025400981b1064a07b404b4013812a07e4112820f013a0b242d78013003e108c21090b700121cb419680d314c2054a00fc1f90409004e10785af000e07e4112950105aa0e9c92590770c020e0c2f9801304f61cb4243813d003e042416d822d029638c40cb411986460ea2053c1f902850276164820f0b5e1cb40fc94c90302047404a8007064e07e410c4097812a07e4112812902320c9204ac20f012a08b4164819d000e0fcc10782c9000e0c9c1bf8095044a052c0b181a50342025c91386f306fe0e2412582ff0e464a8204bc6ed012b083c151809d044a010c04b82af012a091c0ac82c9033a0d646e8827b296e01a40978f8b004902761578095013a0d2410782c9033a07e405386e5097e04bc13d834a825f01a41ad40a78b5e1cb4053409d868e069416481a1041e001c0fc8225013a21bc39e832d04fa4a8c10e409d812a0abc10781a5059216bc112872d21ea02749ab81ab063d02760fc820f059216bc396800705460fa437284bf058a00f404e4095868e083c0d282c90b5e07e4112812f05660bcc0af80951cf61cb487a831f91c24592179c22506de083c2d781f90e5a094c1f442b3825e08941b78347041e069416481a1000e07e4437873d065a09f410ed22f04a6087407b80db003e1d2c27d911e825f0b24107800703f204bc39e827d063d04be11281f9041e0d1c0d282c90b5e0674003812f0e5a0dbc12980a785660a1413880a68567446c14e914e825f0dbc0af82f3012a39ec09782b3027a03c413d81d11e990abe157820f059216bc0ce800706920d640e7827b02fe04a40e8872d01e23dc21acc20f0697001c15d4349841e0b240038326863f0acc09e42af868e083c0d282c90b5e067400381f9044a0a8c1a48723063e0abc193c3270e790abe15787e2863f4a8c0d5831e8693083c00381a5059206740d082bb039e075c1c4837f04960bfa1a3c20f0592001c09681ed02fe0cce0e782ba855f21941574325841e03ec39681b102120c92193c27d057504260fc820f074e0422192c149064a0b2415d4325841e07e40d88129039e09f40bf873d0de2034a190d15d22f20a447974119823205fa18cc32506320c8426881ef059e0044599431986420c6408b84d103c62ea2190c321063208fc5cb432186420e440088b2103de0c9618c811686430fb419081bf03f6045a190cd1907da0d2218cc1f904850c5e1508aa8862745248a8829d22390c3e052818304390bf6780826122610bc63278028859f07ec67541e583ca43aa157d13b22b609c48bb425986424f120fad059053a417a0bac1cf13090296052825902ea40f20c7c117005a07d40c5904504ee417a0b6c1fb19c902360b6818f03220232140c191043909fe021852e809b01240268266803b007481f83cf1d81007600e8291053e40f203ec07d2099096614e8271209108ee2508196842b078c0f7927f11f22b0a0b6c1bb2a0205b40ca8ead1d4e09dc754410d87320b74088810c82eb05d4052414d829a0854872826121cd085614a829121d9035e10a823b1fee0a447fe40b381660f4c21140b387a64b2c06b939b061d018e03180b28477085414082611fe9034e06991651e3e0a448a7422185560c0210ec317055d007600e8ebc8213532483b8108840b08140914219856a058c16642038a0e08242c587d726cd06160fd81ef076e2c5a0b7c18504fe05bc1488f20830b459c8a482951e3505be142827e829b3b9477182851dcd03de1c280f704e20a7487340f7a1c20a1486e40e1825205fa060c72304463aca059c3251dc9018e0c781951fb9009e0e981911d65000e0318057000601441ec80e101820a4472a8027048e02cc101402780a2000c01340c180c6000c02880f3228102ce024938524b60b3c254406380c63c9c00180511af6015c1ec80e1048e02cc024834a80c7000c02883d900ae1ee408e9385214a014c104814d0302) (q (ReplayFast.packedGroup 6 0x5a200ec053049204ec009808d000a01fc00e831501ea00ac0268029022e050c18592891cf6089c103892508ae025c53f401d80220014124813b00fe004c046805302c61e2c0e4832902460b8407b801d00be045c42682ca80bf02c40c4805f016e3c2207bd1b927a604ec0d683790a6501fe29b83c8805700149d38181011a092409d8315005200ac03f814280570c542738011030202340f59289044e02c422b8251005503d611b831481c306b425882a904ce0efc12d813481a704cc1d940bd802624ec052c1e307b5028605080a50026080415e80ab82c6003c0a1824f005a07940c8818b017a52f434c806905da3e041ce905e814302940b18143049e090405080aa817b3fcc13b90108157004c0b08372814302940b18143019608b40098557035a02347c483ef0142063c36f82a90156129428540a5824602f403580a501c2048c05e801300120474100893a817b004c2ab8123281202f49e180af01a6045c10084bf066221d2069c1230502034a070c18b01a7093c07b40bd815e0184121831306ca44a2030c0d3024602bc009855704120c4c0bf8245039e236c1a68345281201ac09980a5227e02f4290806104561ce401b40d38026155c104820102fe073c49d40d18b5e0ac407d40c7a3b64dc41f5405d80ba476a062c111022628c205bc2711df502ce1da82ed05b201c49b640a7841a0532048c1ef02a501dea3f93c28043184435b4013816e02440fc820f000616bc009807702c61cb4062827d0e7a54040694013816608b405381f900260c2c2fa812d00b208940688021016e468c3249289000600142738559036606640d7838d072e47b445c40b381a207e4009830b0c92087c94480a7025a02dc0cf8225041e000c063817f04f2496c0e782cb001220d405983e504510346001820f0b5e1cb411281f90026058c063821f2692024400f40c7802607e40f5821f0006083c2d780910e5a0ad2053c00300261e2c03bc01301c207e427380e1045a052c05b8225014e12840638077018a06bc13e8221032e161492040c7844a07e40538a9b01a202dc0cf809104ad029e06880c70122029a068c0e10006083c2d780c7016e02440fc822500260c2c10f80590bea1924068872d05990346116814b24b6034400493ee81c3000c070812902fe073c1ac40e1818e02440fc822501c242940ff40e1818e02440fc816e818f02dc0fc9500816f000c0df80b7035e0aea05bc003041e16bc39681f9002602dc18585f503d6016410f8091044a031c0a58163045a139c16680d188b208ea063c003041e16bc39681f9002602dc0f5821f01220ad43dc8251034d02de001820f016e16bc116809103f2031413e827b1ba2075c396873d0c020dfc1c5811903f208940018013153618dc0e28293059502de10780b70006083c2d781f901221cb408440b7830a0312048c19d0037000c0df82bb039e374400180130596006c0e7827b00d2374406c80b7039e374400180130036075c04280c70d3e1e2a00dc27b039e075c1bf801b027603d4882401b839e374413d81d7010a024400d81d1018f000c00982cb04960a6a042c085018a073c6e84085841e0a8c0d281a1044a083c0428091000616bc06281cb04fa1cf4396901d222241ac8ae80f904a6258413b814f227a06e44af92a2818b0d64001c35303f208941078013018e0bb416c83e302b605540ce82f90006058c0ac8005018a090c06e86d50c02108c07040c5839e06bc8da858b234609b42f685f506161b549dd81228007004c11281f906a6031c17683e305b2073c0d7811b06d20fec1618387000604a48da858b0daa468c2f6822b27760782001c013018e0f8c1b482c3023608940fc82ed033a1a9c001814901a24ff413580c504861c8c0cd84e7200e1c440db82e71eb9031e0dd81b102360da40a4835303f20894009818d06164a2406386491cf605b40b88163032604f48b7418d831a058c0e6418d837606341b4814906a6004c0c980dd027a45843a490f0839b06c41128149023623ac0b6872306a6004c06e813d232d06ee0d8811b06d205241a981f9044a083c0098519043e0cb49178193027a06d40b188eb02da465a0dad16121e21d2c8b741b18292083c0dd820f0e7a06360a483530026064c06e813d22e2058c8cc411b82920d4c0fc820f00260b4c11e81bb023606c40da411b838e0da41dd83fb071a0b4c107873d031a0b04158812d03f20894009830b0bea17cc3239395058609341298827045e0bfc15a811b09ee06620dac149047a071c1a98013036906ee1bd81dd069d06d606e813d230506c60e3823d03621cf406e813d233106c613288188213042406940e180be038415a4199845a128c0cb4193802607e4150839a831b0e04a13418584fa1cf204fc09f054e0bea0b8c3df066e0e0417a416d81aa07740a9c33f0e1e255209ec3a3021f2ccc3578ae681c31cb40c940af821e02bc1648160815f04f40e780af001e004c0708116827b004c09e810f076504f6087813383de078c562410f821e004c04380af001e0c5449d410f859207ec00780af062a4b8a057c133039a04f40a9817702da0a2c9d780af031a31b4653810f17120cbc588416d826604f40e6815302ee05c40b68f8903f631b20bbc70f075a0dda0b8c1cd026604f40a9816183f6057e0f78b1082a7004c548828b1546) (ReplayFast.packedGroup 6 0x6e047808900490056106801c801f402c0c890fa801300cc020801500120004007913121fe006c1258241215e434c30c803b005602848a8851f00a64fdc43090110fb609643e7931e805700ac004802d0036045c094822d000a0a8c1e486bb00a60034069400f805600b4004801b001d00ce1278008801f003c019402d8012093c0c08041005600540048001006a00fc35d818b005900d6000818b05d500ae00a8009003600ac08b812906720a8c12980608057002400d80150002060c0c5803504aa00e403793c5005500e600d830f0142014c19c813b00ed00d67f390e321ee4f0c138806f03c900ae7f99007053a404200ac009010a002412780090086024c036845f002a0004022802b0a3e014c0d591c3007200d417290d327ee43fa01ac00900020a141aa90f727ee433a015c0450012010c049806d29b6117c0158015000203349ab855701a213e401a892d028e011c7fd828505c9011e0c390eb221e017485e4035806a401c1089176808b425400a8129067201e2020c253001100e687591510e96456a015c24b001100560048471001e010c000801326ae08b4178837104fe005404e81170846034405e8047028a0b0c03940158012004c116827f000a08b400980e101a5002600080130056003c116814b001217a400a82f10d56097c0e18aa9008200e436d81eb043e192402289251ba2034a022d01921b2455c8cc92651e5500e60078013155200e479040418056003c009801505e2097c019c26515510056015814b045a004c0028015006619640a183c90096180492c80ff05c500ce0158013002a003c004814b045a001400080330082050c73483c90096034c03a92cb07a64aa409891a0808300ac0098015001e2aa411681eb2512089c4928dd101a6026c49d40339e423c040f5864906223c3c019812e802b0024015800f0002005402781eb043e192416681891e1e00cc76f401584be00242f485f5000219640c4814303b619449d880411e5d0026015814b001e004c0028001061601140a183090096097c0c48d8b09ce4cdc924805305c60054004947f094a4682027c1891e41012e0078aa904ca3c840738fb6808b00ac007830b00260bc412f8117155212c401c82651e4100e613280ed1ecd00ae015865902de00e40258f1b053a3c0432c816f002601142ab85351e5e49249bb8040809705f4130912910ce45e43a2857722ed01160299336807300ac32c816f000a1944022817d04c244a472d91790072239a022c65902de19440028f1b1b163cbc14e8f01007201063a28f2c807317a42fa80130a264e5438f8557084204b41be84a702a100ae0158f21000200e401ec0af061500e632486470c8a3b7c787832100670c6c29080c680570004015916700721ee48038033229200bc8bc803d0c924994867403d815e2142017c0af043d00ae015802f007307fc05781ea805f004c0178035815e0c5a017c7b904bd00ae14f801305fa00ac08b909500c900ae14f82fd02de004c000802b1a9a01e486980650c0241dc91a8fb723120f3414c8937079624ca015ce6902de001412480530a6a14ac2548a9b231212d47b390af2486015c869861304de0a3a010c003040100060009059001e00840d1802b20be00bc0f5904c805f00ac82f800120b200840d18489001e376c6ee802f1d960a0c02c9045045a11bc42884af251200d479c864900a2419c0279033073e40ba017c02b04a6417a015c00120b200840d18ddb1bba004c116802b209a09dc14a90451d964d5c02184af01c200d445b827f20d20dc4968862d02da0d8ca68402b8026000482c8021034612246ed8ddd00560dd403786bb269a419ca04800b00820b8c79c902f046a0d9c83140218002416401c802f20be003c6ed8ddd0026086c116814b08f6045c765825f032a40ec010902f05ee012c96a80b9090e3e1c33b908d20c60dc483390690d8a088a010c0450026045c0009059007211ec12f803d208a086c007802125aa015473b826923563ce48dc821709a501560009059007211ec765802f20be1184826803d00aa4112010c0390002416423d8ecb005e417c230904d007a411416e802100ab1c6c3e640458026045c0009059007211ec765825f043604dc0768f38807300040789058805f000482c800f08f2139a000c001208a00bc01c8045209a0a44765935720d202bc12a821f20761d1c8354045807200bc0008033208900e60178001208a417c13082851d9641349ab886f20d21d14835402f800200f48224001805e000420684c7053e01f40908eca805f00bc765800108ce413401c9067009a000420684c7015e042a01cc04d0912000431c8d81104248941268d6d205d00be23e8001809a131c0fa905f081a000479c834d01de03942418ecb1f02092c234806901b240bc82682ab00b640ca000c4c703ea083482f860f00021b0c36586c920c6419c146802f1f9a00e4156903310e64134093808b1f0203a4765402f808a004c10d802e808b019c3e280eb1f0100be022946d017d000626381f520be10340268489041a00047658123005e03a47c0812720ce18cc0d44001809a122482f84c703ea11a4000904c809b02bc18c403d88ea11b476580f320b100ae7658ddb08c205f4822802b0462097c1c7402b80261184178817d208900a602a91890d8a4662006c00d007a)))) (q (q (ReplayFast.packedGroup 6 0x4600b81328017002c00082ed05b200440c0801904361b549404019857a0002005c00105da00440c0801900164a0200cc019000a000417680fd05b201c40c08053006605ea00cc0010022060417687270017002c00d401780ce0002007c00f041a010400b801d1746000400c82b101a2019c014802503de2aec36c8ace804b0ed428880248053000400b8067003a00640c080a9049e04e41da802505a2254c0ef4019801e0834007821b0002006439e86ff004600a49d981de8053000400c80230e7a005c054839280474e5401a4019802e00040c08019004a0f7c011834305ae0d7412083368047007400080170032009400780230e4604b40e3807c803b086c0074019841a003e00b800103020af4161824f0482094c00783df003249a419d94b303e2014c014801d0e464e5416082c700fd007602080010562035429b80ab01b50066020800f0302092c0008067002e0074029873700ee0b7c01a82b1003200fe0f78aba806b1c8c84683bb038e04fa00ec001002e060415e825303e20254196833d0142010c8ec93bb26ae010400b801d00020af404b824f0482003c1ef8335072a5384129809b0369007602082a10095003e0208001002e0af40128053012e01b40008067030201dc129824f003a0994007402980820004033818100a601dc00b82bd04a6092c127894d05620c1404b806d003a0354132917e804b0094020834e803b005c0c08078803301040c08077002e2e8c16e8351018a1c4c3918fe304aa40341328078802f00740008019002e0834176818100ad00660008011003208f410d80388033000416c818100b200041768019002e06041068ccf00370b6415e82fa802f000417682d902ce007400d8475002d00660008181003200a41b1824b006a014c059403585da0b7c10d86988053006410d8001047a006416c801103a20bb40c0869902ca0b0c1ae8075011202b401a81911e9d006600c801d80020b640c080588033000400883e3010e0bb40c0808f250200641da836304964d6c7a2820d02f5006600082d9002207441618015800208f4391801100ea022405680911ed100060b08015003202dc04080a500020604046801d00a203c418a401d9f120f1c144817306d63b940b1913e802b005400cc21b00010056052800103020204002801903f605840468015062a017400e803f03ce02fa00cc1fb00a20294037815e800307ec0208b890032060400081610052014400a83150056068c0324029809e000400c804d005207ec0348ce2809b0584000801900a2013400a831500b601d2027c161000206040148015009e01960de83bf065e1314154404f82c200542d78001005206f40a0801900ea01340fe8088809b00643918051232207ec3cf402982c200a4023c015005500a60b080190346014418a400183f6057c00c813b06560d7c00a802b00a201b418a807d08f2000404f8f2b01ce3efa000c06d07860aa439e85af003201441818001028e011c045872d0051006603580190782058405282890652013c0ab811f00e602d4032801502c6024c181807b009a027c08a40938e7a16bc032830680e70584052832900bd013e6828329011646e200cc181009e4b4403581ad0eaa04b40c091b91636006496a93c102021a442438072809f024c194804f003252dc13d409383f606040f78b1315de084c04987130b5e07dc43d409383de06045898aef042616fc39683510e2609d41b693e680d705840fd806b00df0ca48d2805e80d72e24020c1dd0082078c51d800300d501060a481cb03c6010449d406b8396078c15d8149127501a6034806b012601ba01cc0af007100b6057802c817f02bc0974007800e06ca05dc007040502e605780c0816f02bc12140b1815e2aa2051c0070145027e05780b0813b02bc11c409b800e22da04cc0af021d025e05781c0812702bc105408b815e5312044c0af04d5021e0039414810b001c851407f815e0a1a03ec00704c501ee0578007019101e6057927e80eb02bc3534073800e162a037c0af17c101b605780dc80d702bc68c40698d0e04aa032c00700d201ac0ea400d82920034946405d800e0172030c0530141017e05782ca80bb180418681d4802b02bc00a405b834600aa02cc2bd113d015e15e836080ab058c0914051815e1e2a01ac0af0069013e0a4890880330524906400d80320032025c0af175100c60188ac8808f02bc6654045815e2cca020c003010d00fe00381ad07ce50540ba82a502ce02ec098403b800e05fc104802a80730b7400181390e4600ec08681ef1656054c01c8b3e807707bc01d8b2305ba054c1d68b370eca22543d1868306a21c8c01f869d160900fe1ae82c30d4e440a01dc1e303de00ec38a811105ba1c8c00181390db203ec9d382e924fe0854071901315720adc353403b8e2a044416e8723000604e40f782731602332c01cc4d12036058c80140358d4e033c79a402d81ba3ac40f7810e800f09240038021039e04cc00383b9006a00b41238670806b09240038021039e1e5a016c0070492073c0164007849200d40038332806b073c49d81cf014900ce1da82d9013e3ee2016c72d004900ae0098556804b00940108003030600ac0a3814503de2af403d815d17063e240bb8b62805700c40f78098804b000c0bc80210e7a0b2415e80dd024a419200ec1cf01c1) (ReplayFast.packedGroup 4 0x400882ed05b206bc00b800b05de003c0c08005003200ac45986010036007403080bb0322008c18e803a804700140d7809b01e100760008019002e002c17780df005e006c040800f03220944777401b80320204000801700160bbc00781ef003600bc1bd8eb480370004005800f010207bc1778ead04ca011200cc08100020044176823d0016003c02985370032006c75b80b902c6007406b401b8032000400882ed0a6e14e402983e300160bbc007809d003a00dc00d874907ea0d8c0b180a6803b0004008823d001600f41b18e7b2771006e000801105da14dc0028081001e3c840c8816302b2015418e8049020d0066000801105da14b40028019000f001c00d4019801e020413282a1001603c403182511e21005e00b800104360d7415e80010102002c177800f03de00b404c806d03223baa00bc001002e08f400c87230016003c00e8023004a065401340258002002c177809080471c8c000800b05de003c04881d2803b0d740004017802e000400c835d03de01045d1800b003a003c7528081041a00041778abb00621c4c7f180230e5a3f9200ec0410002002c17783a08033000400583b506ae0b7c1688083003a000200bc0010682005c00c801d838e23aa00cc2d100020ed400580c2802f01041a8800100160bbc01f400b8016)) (q (ReplayFast.packedGroup 3 0x4c007800b0002000c00881a3000a005402880530012026c2d7805d0e5a018401782cd001a0dca00ac00b0022068c02380148023002c0098011002a0c54005800300be0ca402840158002000c1b940118002000c8d2801306e5003e0d7800b800602f2003c32906e5000e000800b0006045c010820d000a0bb4296800680170004020800314a10006007800100220bb400b818107c6021c00c820d02f6040c0828ccf043608f40d7800b05de032c0a581a3007252ac04280a305720ed400a400f80320834000801105da005c00582ef0302003c161816a801f0004008823d0032083407d8017001e1cf4396801e8033) (q (ReplayFast.packedGroup 1 0xe005800f000600440d1800502c6001c2d7802b00ba026c030802f0e5a094c16640078026002c0018001016200249d38a91151208cc0038a708013) (ReplayFast.packedGroup 0 0x4c0018001022d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34027 : (runProg 6 (evenMask 217) (s34027,get4 s34027 0) p34027).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h60 h63 h64 h72 h80 h84 h88 h103 h108 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s34027 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3585,Z7268,(R u1 Z3 1)⟩,⟨(R u16 (R u8 Z797 8) 16),(R (R Z4627 u39 39) u103 103),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5494,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2518 113),Z6430,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u8 Z159 8),Z3858,Z7514,(R u8 Z159 8)⟩,⟨Z1128,Z4986,Z1128,Z1128⟩,⟨(R u109 Z1905 109),(R (R Z5617 u39 39) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2743,Z6696,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z441 65),Z4156,Z7723,(R u65 Z441 65)⟩,⟨Z1355,Z5129,Z1355,Z1355⟩,⟨(R Z2159 u44 44),(R (R Z5763 u39 39) u103 103),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2927 113),(R Z6847 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z565,Z4426,Z7838,Z565⟩,⟨(R u93 Z1485 93),Z5254,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),Z6018,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3304,(R Z7067 u64 64),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,Z7309,(R u65 Z31 65)⟩,⟨Z934,Z4668,Z934,Z934⟩,⟨Z1759,Z5533,Z1759,Z1759⟩,⟨(R u113 Z2552 113),Z6536,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3882,Z7540,(R u65 Z233 65)⟩,⟨(R Z1172 u24 24),Z5027,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1951,Z5648,Z1951,Z1951⟩,⟨Z2781,(R Z6747 u64 64),Z2781,Z2781⟩⟩,⟨⟨Z492,Z4196,Z7743,Z492⟩,⟨Z1389,(R (R Z5157 u39 39) u103 103),Z1389,Z1389⟩,⟨Z2209,Z5798,Z2209,Z2209⟩,⟨(R Z2994 u124 124),(R Z6873 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4482 u39 39) u103 103),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u29 Z1501 29),Z5283,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2339 45),Z6096,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3331,Z7132,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3712,Z7356,(R u65 Z64 65)⟩,⟨(R u88 (R u84 Z1021 84) 88),Z4916,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1821,(R (R Z5560 u39 39) u103 103),Z1821,Z1821⟩,⟨(R u49 Z2591 49),Z6582,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z295 u72 72),Z4080,(R Z7596 u64 64),(R Z295 u72 72)⟩,⟨(R u88 Z1236 88),Z5063,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1974,Z5674,Z1974,Z1974⟩,⟨(R (R Z2839 u103 103) u127 127),Z6771,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z512,Z4227,Z7771,Z512⟩,⟨Z1413,Z5210,Z1413,Z1413⟩,⟨(R u108 Z2270 108),Z5845,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R (R Z3050 u124 124) u127 127),Z6950,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z718 u80 80),Z4532,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1533 93),Z5424,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2395 45),Z6214,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3427,Z7170,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3763,Z7390,(R u1 Z101 1)⟩,⟨(R u93 Z1076 93),Z4956,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u108 Z1849 108),Z5592,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u84 Z2664 84),Z6656,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u8 Z354 8),Z4114,Z7691,(R u8 Z354 8)⟩,⟨Z1310,Z5100,Z1310,Z1310⟩,⟨Z2070,Z5721,Z2070,Z2070⟩,⟨(R u88 Z2875 88),Z6829,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z546,Z4331,Z7804,Z546⟩,⟨(R u84 Z1447 84),Z5233,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2299 45),Z5978,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7015 u64 64),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u16 Z781 16),Z4572,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1581 93),Z5460,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2490 49),Z6362,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3505,Z7243,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3595,Z7278,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4632 u39 39) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5504,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2522,(R Z6448 u64 64),Z2522,Z2522⟩⟩,⟨⟨(R u84 Z177 84),Z3864,Z7522,(R u84 Z177 84)⟩,⟨(R u88 Z1134 88),(R (R Z4994 u39 39) u103 103),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1924,(R (R Z5625 u39 39) u103 103),Z1924,Z1924⟩,⟨Z2754,(R Z6706 u64 64),Z2754,Z2754⟩⟩,⟨⟨Z459,Z4163,Z7727,Z459⟩,⟨Z1359,Z5133,Z1359,Z1359⟩,⟨(R u108 Z2165 108),Z5772,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u60 Z2950 60),Z6852,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u16 Z570 16),Z4435,(R Z7842 u64 64),(R u16 Z570 16)⟩,⟨(R u93 Z1489 93),(R (R Z5260 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2326 109),(R Z6025 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3311 u124 124) u127 127),Z7086,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3652,Z7314,(R u1 Z36 1)⟩,⟨(R Z960 u20 20),Z4695,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1763,Z5538,Z1763,Z1763⟩,⟨(R u113 Z2556 113),Z6548,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z251 8),Z3886,Z7544,(R u8 Z251 8)⟩,⟨(R u88 Z1179 88),(R (R Z5032 u39 39) u103 103),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1957,Z5656,Z1957,Z1957⟩,⟨Z2785,Z6755,Z2785,Z2785⟩⟩,⟨⟨Z499,Z4203,(R Z7747 u64 64),Z499⟩,⟨Z1400,Z5161,Z1400,Z1400⟩,⟨Z2215,Z5809,Z2215,Z2215⟩,⟨Z2999,Z6879,Z2999,Z2999⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4508,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1505 29),(R (R Z5288 u39 39) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2359 109),Z6148,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3341,(R Z7144 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3721,Z7364,(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1026 84) 88),Z4923,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1828,Z5566,Z1828,Z1828⟩,⟨(R u113 Z2605 113),Z6596,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z299 u72 72),Z4087,Z7608,(R Z299 u72 72)⟩,⟨(R u88 (R u84 Z1245 84) 88),Z5067,(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z2041,(R (R Z5682 u39 39) u103 103),Z2041,Z2041⟩,⟨Z2846,Z6777,Z2846,Z2846⟩⟩,⟨⟨Z525,Z4232,(R Z7775 u64 64),Z525⟩,⟨Z1419,Z5215,Z1419,Z1419⟩,⟨(R u108 Z2277 108),Z5864,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u60 Z3061 60),Z6957,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z722,Z4538,Z722,Z722⟩,⟨Z1553,Z5434,Z1553,Z1553⟩,⟨(R u109 Z2421 109),(R Z6232 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3465,Z7182,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3793,(R Z7396 u64 64),(R u65 Z115 65)⟩,⟨Z1095,Z4962,Z1095,Z1095⟩,⟨(R u108 Z1853 108),Z5598,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2675 u124 124),(R Z6670 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u8 Z360 8),Z4123,Z7703,(R u8 Z360 8)⟩,⟨Z1327,Z5110,Z1327,Z1327⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z5727 u39 39) u103 103),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u88 Z2879 88),Z6834,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z551,Z4347,Z7809,Z551⟩,⟨(R u84 Z1456 84),Z5238,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2305 45),Z5990,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3196,Z7028,Z3196,Z3196⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4584,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u93 Z1593 93),Z5468,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),Z6380,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3530,Z7248,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,(R Z7282 u64 64),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4642 u39 39) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1735,Z5516,Z1735,Z1735⟩,⟨(R u49 Z2526 49),Z6512,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3874,(R Z7530 u64 64),(R u84 Z187 84)⟩,⟨Z1140,(R (R Z5004 u39 39) u103 103),Z1140,Z1140⟩,⟨Z1937,(R (R Z5630 u39 39) u103 103),Z1937,Z1937⟩,⟨Z2769,(R Z6712 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z475,Z4172,(R Z7732 u64 64),Z475⟩,⟨Z1369,(R (R Z5140 u39 39) u103 103),Z1369,Z1369⟩,⟨(R u108 Z2175 108),Z5784,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u60 Z2961 60),Z6857,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u16 Z577 16),Z4447,(R Z7847 u64 64),(R u16 Z577 16)⟩,⟨(R u93 Z1493 93),Z5264,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),Z6036,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7093,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3672,Z7323,(R u1 Z40 1)⟩,⟨(R u84 Z970 84),Z4904,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1791 u39 39),Z5546,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2575,Z6562,Z2575,Z2575⟩⟩,⟨⟨Z267,Z4055,Z7559,Z267⟩,⟨(R u88 Z1184 88),Z5047,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1963,Z5661,Z1963,Z1963⟩,⟨(R u63 Z2802 63),Z6760,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z503,Z4211,(R Z7758 u64 64),Z503⟩,⟨Z1404,(R (R Z5167 u39 39) u103 103),Z1404,Z1404⟩,⟨(R u108 Z2221 108),(R (R Z5821 u39 39) u103 103),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u60 Z3009 60),Z6887,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4522 u39 39) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1509 29),Z5294,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2363 109),Z6160,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3357,Z7150,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z87,Z3737,Z7372,Z87⟩,⟨(R u88 (R u84 Z1033 84) 88),(R (R Z4929 u39 39) u103 103),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1837,Z5572,Z1837,Z1837⟩,⟨(R u113 Z2615 113),Z6608,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z340,Z4095,Z7618,Z340⟩,⟨(R u93 Z1281 93),Z5088,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u8 Z2046 8),Z5693,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6798,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z534,Z4239,(R Z7786 u64 64),Z534⟩,⟨(R u60 Z1429 60),Z5220,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u108 Z2286 108),Z5958,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z6990,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z767,Z4556,Z767,Z767⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5441,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u108 Z2466 108),Z6260,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3491,Z7206,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3813,Z7492,(R u65 Z125 65)⟩,⟨(R Z1116 u24 24),(R (R Z4971 u39 39) u103 103),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1857,Z5603,Z1857,Z1857⟩,⟨(R u113 Z2708 113),Z6678,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z4132,Z7708,(R u16 (R u8 Z368 8) 16)⟩,⟨Z1341,Z5118,Z1341,Z1341⟩,⟨(R u45 Z2084 45),Z5734,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u88 Z2884 88),(R Z6838 u64 64),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z557,Z4356,Z7813,Z557⟩,⟨(R u29 Z1470 29),Z5243,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2314 109),Z5998,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3208,(R Z7036 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u16 Z789 16),Z4596,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u88 Z1637 88),(R (R Z5481 u39 39) u103 103),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2510 113),Z6392,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3540,Z7255,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3633,(R Z7289 u64 64),(R u65 Z27 65)⟩,⟨(R Z907 u20 20),Z4651,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1750,Z5525,Z1750,Z1750⟩,⟨(R u49 Z2532 49),Z6524,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3878,Z7535,(R u65 Z221 65)⟩,⟨Z1167,(R (R Z5013 u39 39) u103 103),Z1167,Z1167⟩,⟨Z1947,Z5636,Z1947,Z1947⟩,⟨Z2776,Z6738,Z2776,Z2776⟩⟩,⟨⟨Z486,Z4182,Z7738,Z486⟩,⟨Z1378,(R (R Z5149 u39 39) u103 103),Z1378,Z1378⟩,⟨Z2180,(R (R Z5792 u39 39) u103 103),Z2180,Z2180⟩,⟨Z2989,Z6861,Z2989,Z2989⟩⟩,⟨⟨Z594,Z4462,(R Z7851 u64 64),Z594⟩,⟨(R u93 Z1497 93),Z5278,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2335 45),Z6080,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3320,Z7120,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3690,Z7351,(R u1 Z44 1)⟩,⟨Z988,Z4912,Z988,Z988⟩,⟨Z1815,Z5552,Z1815,Z1815⟩,⟨(R u49 Z2587 49),Z6570,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z290,Z4070,(R Z7566 u64 64),Z290⟩,⟨(R u88 Z1229 88),Z5059,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1969,Z5667,Z1969,Z1969⟩,⟨(R Z2835 u127 127),Z6766,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z508,(R (R Z4222 u39 39) u103 103),Z7766,Z508⟩,⟨Z1409,Z5176,Z1409,Z1409⟩,⟨(R u108 Z2225 108),(R (R Z5828 u39 39) u103 103),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6931 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z684 16),Z4527,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u93 Z1529 93),Z5303,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2383 45),Z6192,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3413,Z7165,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,(R Z7376 u64 64),(R u1 Z91 1)⟩,⟨Z1042,Z4933,Z1042,Z1042⟩,⟨Z1845,Z5582,Z1845,Z1845⟩,⟨Z2628,Z6624,Z2628,Z2628⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4100,(R Z7629 u64 64),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1293 93),(R (R Z5094 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u8 Z2050 8),Z5712,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2871,Z6810,Z2871,Z2871⟩⟩,⟨⟨Z542,Z4248,Z7794,Z542⟩,⟨(R u84 Z1441 84),(R (R Z5227 u39 39) u103 103),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R (R u108 Z2293 108) u124 124),Z5966,(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7011,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z774 u80 80),Z4563,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1567 29),Z5454,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u108 Z2473 108),Z6288,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3498,Z7238,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3827,Z7498,(R u65 Z129 65)⟩,⟨(R Z1121 u24 24),Z4979,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u108 Z1861 108),Z5611,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2726 113),Z6684,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4148,Z7718,(R u1 Z408 1)⟩,⟨Z1349,Z5123,Z1349,Z1349⟩,⟨Z2136,Z5757,Z2136,Z2136⟩,⟨Z2893,Z6843,Z2893,Z2893⟩⟩,⟨⟨Z561,(R (R Z4390 u39 39) u103 103),(R Z7817 u64 64),Z561⟩,⟨(R u29 Z1475 29),(R (R Z5250 u39 39) u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2318 109),Z6010,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7057,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 Z793 16),Z4615,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u88 Z1650 88),(R (R Z5486 u39 39) u103 103),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2514 113),Z6412,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3566,Z7260,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,Z7269,(R u1 Z5 1)⟩,⟨(R u16 Z800 16),(R (R Z4628 u39 39) u103 103),(R u16 Z800 16),(R u16 Z800 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5495,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2519 113),Z6436,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3859,Z7516,(R Z165 u20 20)⟩,⟨Z1131,Z4989,Z1131,Z1131⟩,⟨(R u109 Z1906 109),Z5618,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2748,(R Z6700 u64 64),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4158 u39 39) u103 103),Z7724,(R u65 Z446 65)⟩,⟨Z1356,(R (R Z5130 u39 39) u103 103),Z1356,Z1356⟩,⟨(R Z2160 u44 44),(R (R Z5764 u39 39) u103 103),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u113 Z2928 113),Z6848,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z566 16),Z4427,(R Z7839 u64 64),(R u16 Z566 16)⟩,⟨(R u93 Z1486 93),Z5256,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2323 109),Z6020,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3305,Z7082,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3647,Z7310,(R u65 Z32 65)⟩,⟨Z936,Z4679,Z936,Z936⟩,⟨Z1760,(R (R Z5534 u39 39) u103 103),Z1760,Z1760⟩,⟨(R u113 Z2553 113),Z6538,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3883,Z7541,(R u65 Z239 65)⟩,⟨(R Z1173 u24 24),(R (R Z5029 u39 39) u103 103),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1953,Z5653,Z1953,Z1953⟩,⟨Z2782,Z6748,Z2782,Z2782⟩⟩,⟨⟨Z496,Z4198,Z7744,Z496⟩,⟨Z1394,Z5158,Z1394,Z1394⟩,⟨(R Z2210 u44 44),Z5800,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z2995 u124 124),Z6875,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u108 Z607 108),Z4487,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u29 Z1502 29),(R (R Z5285 u39 39) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2356 109),(R Z6100 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3333,Z7133,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,Z7357,(R u65 Z65 65)⟩,⟨(R u88 (R u84 Z1022 84) 88),Z4917,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1822,(R (R Z5561 u39 39) u103 103),Z1822,Z1822⟩,⟨(R u113 Z2602 113),Z6584,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z296 u72 72),Z4083,Z7597,(R Z296 u72 72)⟩,⟨(R u88 (R u84 Z1238 84) 88),Z5064,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z1975,Z5675,Z1975,Z1975⟩,⟨Z2840,Z6774,Z2840,Z2840⟩⟩,⟨⟨Z518,Z4228,Z7772,Z518⟩,⟨Z1414,Z5211,Z1414,Z1414⟩,⟨(R u108 Z2272 108),Z5848,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R Z3051 u127 127),Z6951,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z719 u80 80),Z4534,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1534 93),Z5426,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6224,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3451,(R Z7171 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3765,(R Z7391 u64 64),(R u1 Z102 1)⟩,⟨(R u93 Z1082 93),(R (R Z4958 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1850,Z5593,Z1850,Z1850⟩,⟨(R u84 Z2667 84),Z6660,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4115,(R Z7696 u64 64),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1321,Z5103,Z1321,Z1321⟩,⟨Z2073,Z5723,Z2073,Z2073⟩,⟨(R u88 Z2876 88),Z6830,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z547,Z4332,Z7805,Z547⟩,⟨(R u84 Z1450 84),Z5235,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2301 45),Z5980,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7022,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4574,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u93 Z1582 93),Z5462,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2491 49),Z6368,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3506,Z7245,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3596,Z7279,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4634 u39 39) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5510,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2523 49),Z6496,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3866,Z7523,(R u84 Z181 84)⟩,⟨(R u88 Z1135 88),Z4995,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1925,(R (R Z5626 u39 39) u103 103),Z1925,Z1925⟩,⟨Z2757,(R Z6708 u64 64),Z2757,Z2757⟩⟩,⟨⟨Z469,Z4164,Z7728,Z469⟩,⟨Z1360,Z5136,Z1360,Z1360⟩,⟨(R u108 Z2166 108),Z5774,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2952,Z6853,Z2952,Z2952⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4440 u39 39) u103 103),Z7844,(R u16 Z571 16)⟩,⟨(R u93 Z1490 93),Z5261,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2328 109),(R Z6026 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3312 u124 124) u127 127),Z7087,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3653,Z7316,(R u1 Z37 1)⟩,⟨Z962,Z4703,Z962,Z962⟩,⟨Z1765,Z5540,Z1765,Z1765⟩,⟨(R u113 Z2557 113),Z6550,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z261 8),Z4051,(R Z7545 u64 64),(R u8 Z261 8)⟩,⟨(R u88 Z1180 88),(R (R Z5034 u39 39) u103 103),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1960,Z5657,Z1960,Z1960⟩,⟨Z2786,Z6756,Z2786,Z2786⟩⟩,⟨⟨Z500,Z4204,Z7754,Z500⟩,⟨Z1401,Z5163,Z1401,Z1401⟩,⟨(R u108 Z2217 108),(R (R Z5817 u39 39) u103 103),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u60 Z3003 60),(R Z6880 u64 64),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4516,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1506 29),(R (R Z5290 u39 39) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2360 109),Z6150,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3351,Z7147,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,Z7365,(R u65 Z69 65)⟩,⟨(R u88 (R u84 Z1027 84) 88),Z4924,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1830,Z5567,Z1830,Z1830⟩,⟨(R u113 Z2612 113),(R Z6598 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z300,(R (R Z4091 u39 39) u103 103),Z7609,Z300⟩,⟨(R u88 (R Z1251 u72 72) 88),Z5068,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨(R u8 Z2043 8),(R (R Z5683 u39 39) u103 103),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2852,(R Z6778 u64 64),Z2852,Z2852⟩⟩,⟨⟨Z530,Z4234,Z7782,Z530⟩,⟨(R u60 Z1420 60),Z5216,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u108 Z2279 108),Z5874,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u60 Z3067 60),Z6984,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z724,Z4547,Z724,Z724⟩,⟨(R u29 Z1554 29),Z5436,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6244,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3471,Z7183,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3794,(R Z7397 u64 64),(R u65 Z116 65)⟩,⟨Z1101,Z4964,Z1101,Z1101⟩,⟨Z1854,Z5599,Z1854,Z1854⟩,⟨Z2681,(R Z6672 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z4124,(R Z7704 u64 64),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1329,Z5113,Z1329,Z1329⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z5728 u39 39) u103 103),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u88 Z2881 88),Z6835,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z554,Z4351,Z7810,Z554⟩,⟨(R Z1462 u124 124),(R (R Z5239 u39 39) u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2306 45),Z5992,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3205,Z7029,Z3205,Z3205⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R (R Z4591 u39 39) u103 103),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R Z1604 u127 127),Z5469,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2507 113),Z6382,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3531,Z7249,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,Z7284,(R u65 Z24 65)⟩,⟨Z883,(R (R Z4643 u39 39) u103 103),Z883,Z883⟩,⟨Z1736,Z5521,Z1736,Z1736⟩,⟨(R u49 Z2529 49),Z6514,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3875,Z7531,(R Z189 u72 72)⟩,⟨Z1146,Z5005,Z1146,Z1146⟩,⟨Z1943,Z5632,Z1943,Z1943⟩,⟨Z2771,Z6720,Z2771,Z2771⟩⟩,⟨⟨Z478,Z4174,Z7733,Z478⟩,⟨Z1370,Z5141,Z1370,Z1370⟩,⟨(R u108 Z2176 108),(R (R Z5789 u39 39) u103 103),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u60 Z2962 60),Z6858,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z579,Z4448,(R Z7848 u64 64),Z579⟩,⟨(R u93 Z1494 93),Z5266,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2332 45),Z6052,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3316 u124 124),Z7096,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3674,(R Z7331 u64 64),(R u1 Z41 1)⟩,⟨(R u84 Z971 84),Z4906,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1812 u103 103),Z5547,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2576 49),Z6564,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z281,Z4056,(R Z7560 u64 64),Z281⟩,⟨Z1186,Z5049,Z1186,Z1186⟩,⟨Z1966,(R (R Z5664 u39 39) u103 103),Z1966,Z1966⟩,⟨(R u63 Z2805 63),Z6761,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z504,Z4212,Z7761,Z504⟩,⟨Z1406,(R (R Z5168 u39 39) u103 103),Z1406,Z1406⟩,⟨(R u108 Z2222 108),(R (R Z5823 u39 39) u103 103),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u63 Z3012 63),Z6896,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4523 u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1510 29),Z5296,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2364 109),(R Z6168 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3359,(R Z7151 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z88,Z3738,Z7373,Z88⟩,⟨(R u88 (R u84 Z1034 84) 88),Z4930,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R Z1839 u44 44),Z5573,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2616 113),Z6610,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z343,Z4096,(R Z7622 u64 64),Z343⟩,⟨(R u93 Z1286 93),Z5089,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2047,Z5694,Z2047,Z2047⟩,⟨(R (R Z2866 u24 24) u64 64),Z6801,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z536,Z4240,Z7789,Z536⟩,⟨(R u60 Z1432 60),Z5223,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R u108 Z2289 108) u124 124),Z5960,(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z7000 u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4558 u39 39) u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1564 29),Z5443,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u108 Z2467 108),Z6272,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3493,Z7207,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3821,Z7493,(R u65 Z126 65)⟩,⟨(R Z1117 u24 24),Z4972,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u108 Z1858 108),Z5604,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2713 113),Z6680,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z4134,Z7709,(R u16 (R u8 Z371 8) 16)⟩,⟨Z1343,(R (R Z5119 u39 39) u103 103),Z1343,Z1343⟩,⟨(R u109 Z2116 109),Z5736,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u88 Z2885 88),Z6839,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z558,Z4362,(R Z7814 u64 64),Z558⟩,⟨(R u29 Z1471 29),Z5245,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2315 109),Z6000,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3209,Z7039,Z3209,Z3209⟩⟩,⟨⟨(R u16 Z790 16),Z4599,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u88 Z1641 88),(R (R Z5482 u39 39) u103 103),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2511 113),Z6396,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3542,(R Z7256 u64 64),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3639,(R Z7291 u64 64),(R u65 Z28 65)⟩,⟨Z908,Z4655,Z908,Z908⟩,⟨Z1751,Z5526,Z1751,Z1751⟩,⟨(R u113 Z2549 113),Z6528,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3879,Z7536,(R u65 Z226 65)⟩,⟨(R Z1169 u24 24),Z5016,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1948,Z5638,Z1948,Z1948⟩,⟨Z2777,Z6743,Z2777,Z2777⟩⟩,⟨⟨Z488,Z4183,Z7739,Z488⟩,⟨Z1380,Z5151,Z1380,Z1380⟩,⟨Z2182,(R (R Z5794 u39 39) u103 103),Z2182,Z2182⟩,⟨Z2990,(R Z6862 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u108 Z595 108),Z4464,(R Z7852 u64 64),(R u108 Z595 108)⟩,⟨(R u93 Z1498 93),Z5279,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2336 45),Z6082,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3325,Z7124,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3707,(R Z7352 u64 64),(R u1 Z45 1)⟩,⟨(R u88 (R u84 Z1016 84) 88),(R (R Z4913 u39 39) u103 103),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨(R Z1817 u103 103),Z5554,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2588 49),Z6572,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z291,Z4074,Z7580,Z291⟩,⟨(R u88 Z1231 88),Z5060,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1971,Z5668,Z1971,Z1971⟩,⟨(R Z2836 u103 103),Z6768,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z509,(R (R Z4223 u39 39) u103 103),(R Z7767 u64 64),Z509⟩,⟨Z1410,Z5179,Z1410,Z1410⟩,⟨Z2235,(R (R Z5830 u39 39) u103 103),Z2235,Z2235⟩,⟨(R (R Z3047 u124 124) u127 127),Z6946,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z686 16),Z4528,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u93 Z1530 93),Z5305,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6200,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3417,(R Z7166 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3760,Z7383,(R u1 Z92 1)⟩,⟨(R u29 Z1044 29),Z4935,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u108 Z1846 108),Z5587,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u60 Z2639 60),(R Z6626 u64 64),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4104,(R Z7632 u64 64),(R (R Z350 u72 72) u103 103)⟩,⟨Z1304,Z5096,Z1304,Z1304⟩,⟨(R Z2051 u39 39),(R (R Z5717 u39 39) u103 103),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2872,Z6813,Z2872,Z2872⟩⟩,⟨⟨Z543,Z4318,(R Z7795 u64 64),Z543⟩,⟨Z1442,Z5228,Z1442,Z1442⟩,⟨(R (R u108 Z2294 108) u124 124),Z5968,(R (R u108 Z2294 108) u124 124),(R (R u108 Z2294 108) u124 124)⟩,⟨Z3158,Z7012,Z3158,Z3158⟩⟩,⟨⟨(R u16 Z778 16),Z4564,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5455,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2475,(R Z6290 u64 64),Z2475,Z2475⟩,⟨Z3500,Z7239,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,Z7499,(R u65 Z130 65)⟩,⟨(R u88 Z1122 88),Z4980,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u108 Z1862 108),Z5612,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2731,(R Z6686 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z421 1),Z4151,Z7719,(R u1 Z421 1)⟩,⟨Z1350,Z5125,Z1350,Z1350⟩,⟨Z2156,Z5759,Z2156,Z2156⟩,⟨(R u49 Z2895 49),Z6844,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z562,(R (R Z4392 u39 39) u103 103),Z7835,Z562⟩,⟨(R u29 Z1477 29),Z5251,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2319 109),Z6012,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7060,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R (R Z4623 u39 39) u103 103),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R Z1655 u80 80),Z5488,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2515 113),Z6416,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3572,(R Z7264 u64 64),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3591,Z7270,(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4630 u39 39) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5499,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2520 113),Z6440,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3860,Z7517,(R u84 Z175 84)⟩,⟨(R u88 Z1132 88),Z4991,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u109 Z1917 109),Z5621,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2749,Z6704,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4159 u39 39) u103 103),Z7725,(R u65 Z447 65)⟩,⟨Z1357,Z5131,Z1357,Z1357⟩,⟨(R Z2162 u44 44),(R (R Z5766 u39 39) u103 103),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u113 Z2933 113),Z6850,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z567,Z4432,Z7840,Z567⟩,⟨(R u93 Z1487 93),Z5258,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2324 109),Z6022,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3306,Z7084,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,Z7311,(R u65 Z34 65)⟩,⟨(R Z958 u20 20),Z4687,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1761,Z5535,Z1761,Z1761⟩,⟨(R u113 Z2554 113),Z6540,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z244,Z3884,Z7542,Z244⟩,⟨(R u88 Z1175 88),(R (R Z5030 u39 39) u103 103),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1954,Z5654,Z1954,Z1954⟩,⟨Z2783,Z6753,Z2783,Z2783⟩⟩,⟨⟨Z497,Z4200,Z7745,Z497⟩,⟨Z1395,Z5159,Z1395,Z1395⟩,⟨(R Z2211 u44 44),Z5803,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z2996 u124 124),Z6876,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u108 Z611 108),Z4491,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u29 Z1503 29),(R (R Z5286 u39 39) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2357 109),Z6128,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3335,Z7135,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3718,(R Z7361 u64 64),(R u65 Z66 65)⟩,⟨(R u84 Z1024 84),Z4919,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1824,(R (R Z5562 u39 39) u103 103),Z1824,Z1824⟩,⟨(R u113 Z2603 113),Z6588,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z297 u72 72),Z4084,(R Z7604 u64 64),(R Z297 u72 72)⟩,⟨(R u88 (R u84 Z1240 84) 88),(R (R Z5065 u39 39) u103 103),(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z1976,(R (R Z5680 u39 39) u103 103),Z1976,Z1976⟩,⟨Z2841,Z6775,Z2841,Z2841⟩⟩,⟨⟨Z519,Z4230,Z7773,Z519⟩,⟨Z1416,Z5213,Z1416,Z1416⟩,⟨(R u108 Z2273 108),Z5853,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u60 Z3054 60),Z6953,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z720 u80 80),Z4535,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1535 93),Z5432,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2409 109),Z6228,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3455,(R Z7172 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3767,Z7393,(R u1 Z103 1)⟩,⟨(R u93 Z1088 93),Z4959,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1851,Z5594,Z1851,Z1851⟩,⟨(R u84 Z2670 84),Z6664,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u8 Z357 8),Z4116,Z7697,(R u8 Z357 8)⟩,⟨Z1322,Z5104,Z1322,Z1322⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5725 u39 39) u103 103),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2877,Z6831,Z2877,Z2877⟩⟩,⟨⟨Z548,Z4336,Z7806,Z548⟩,⟨Z1451,Z5236,Z1451,Z1451⟩,⟨(R u45 Z2302 45),Z5986,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3183 u61 61),Z7025,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u16 Z783 16),Z4576,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1590 93),(R (R Z5465 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2494 49),Z6370,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3527,Z7246,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,Z7280,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4635 u39 39) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1712,(R (R Z5513 u39 39) u103 103),Z1712,Z1712⟩,⟨(R u49 Z2524 49),Z6500,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z182,Z3868,Z7525,Z182⟩,⟨(R u88 Z1137 88),Z4997,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1930,(R (R Z5627 u39 39) u103 103),Z1930,Z1930⟩,⟨Z2762,(R Z6709 u64 64),Z2762,Z2762⟩⟩,⟨⟨Z471,Z4167,(R Z7729 u64 64),Z471⟩,⟨Z1365,Z5138,Z1365,Z1365⟩,⟨Z2171,Z5779,Z2171,Z2171⟩,⟨(R u60 Z2958 60),Z6854,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z573,Z4442,(R Z7845 u64 64),Z573⟩,⟨(R u93 Z1491 93),Z5262,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2329,(R Z6028 u64 64),Z2329,Z2329⟩,⟨(R (R Z3313 u124 124) u127 127),Z7089,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3656,Z7318,(R u1 Z38 1)⟩,⟨(R u84 Z967 84),Z4704,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1788 u39 39),(R (R Z5543 u39 39) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2558 113),Z6552,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z262 8),Z4052,Z7552,(R u8 Z262 8)⟩,⟨(R u88 Z1181 88),Z5038,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1961,Z5658,Z1961,Z1961⟩,⟨Z2787,Z6758,Z2787,Z2787⟩⟩,⟨⟨Z501,Z4207,Z7756,Z501⟩,⟨Z1402,(R (R Z5165 u39 39) u103 103),Z1402,Z1402⟩,⟨(R u108 Z2219 108),(R (R Z5818 u39 39) u103 103),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z6882 u64 64),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4518,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1507 29),Z5292,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2361 109),Z6154,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3352,Z7148,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,(R Z7369 u64 64),(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1028 84) 88),Z4926,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1831,Z5568,Z1831,Z1831⟩,⟨(R u113 Z2613 113),(R Z6600 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z303 8),(R (R Z4092 u39 39) u103 103),Z7610,(R u8 Z303 8)⟩,⟨Z1254,Z5069,Z1254,Z1254⟩,⟨Z2044,(R (R Z5685 u39 39) u103 103),Z2044,Z2044⟩,⟨(R (R Z2862 u24 24) u64 64),Z6796,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z531,Z4236,Z7784,Z531⟩,⟨(R u60 Z1423 60),Z5217,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u108 Z2281 108),Z5954,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),Z6986,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u16 Z729 16),Z4548,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1555 29),Z5438,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2435,Z6252,Z2435,Z2435⟩,⟨Z3488,(R Z7187 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3799,Z7490,(R u65 Z117 65)⟩,⟨Z1102,Z4967,Z1102,Z1102⟩,⟨(R u108 Z1855 108),(R (R Z5600 u39 39) u103 103),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u49 Z2682 49),Z6674,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z4130,Z7706,(R u16 (R u8 Z364 8) 16)⟩,⟨Z1330,Z5115,Z1330,Z1330⟩,⟨(R Z2082 u72 72),(R (R Z5730 u39 39) u103 103),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u88 Z2882 88),Z6836,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z555,Z4354,(R Z7811 u64 64),Z555⟩,⟨(R u29 Z1468 29),Z5240,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z5994,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3206,(R Z7030 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4592 u39 39) u103 103),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1606,Z5475,Z1606,Z1606⟩,⟨(R u113 Z2508 113),Z6384,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3536,Z7251,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,Z7285,(R u65 Z25 65)⟩,⟨Z901,(R (R Z4644 u39 39) u103 103),Z901,Z901⟩,⟨Z1737,Z5522,Z1737,Z1737⟩,⟨(R u49 Z2530 49),Z6516,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z194,Z3876,Z7533,Z194⟩,⟨Z1148,Z5007,Z1148,Z1148⟩,⟨Z1945,Z5633,Z1945,Z1945⟩,⟨Z2774,Z6726,Z2774,Z2774⟩⟩,⟨⟨Z480,Z4175,Z7735,Z480⟩,⟨Z1375,Z5143,Z1375,Z1375⟩,⟨(R u108 Z2177 108),(R (R Z5790 u39 39) u103 103),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2965,Z6859,Z2965,Z2965⟩⟩,⟨⟨(R u16 Z582 16),Z4451,Z7849,(R u16 Z582 16)⟩,⟨(R u93 Z1495 93),(R (R Z5269 u39 39) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2333 45),Z6060,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3318,Z7105,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3675,Z7345,(R u1 Z42 1)⟩,⟨(R u84 Z972 84),Z4910,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1813 u103 103),Z5549,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2578 49),(R Z6566 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z282,Z4062,Z7562,Z282⟩,⟨Z1200,Z5052,Z1200,Z1200⟩,⟨Z1967,Z5665,Z1967,Z1967⟩,⟨(R Z2810 u39 39),Z6762,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z506,Z4215,(R Z7762 u64 64),Z506⟩,⟨Z1407,(R (R Z5170 u39 39) u103 103),Z1407,Z1407⟩,⟨(R u108 Z2223 108),(R (R Z5824 u39 39) u103 103),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3018 63),Z6912,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z671,(R (R Z4524 u39 39) u103 103),Z671,Z671⟩,⟨(R u93 Z1527 93),Z5298,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2365 109),Z6170,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3395,Z7158,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,Z7374,(R u1 Z89 1)⟩,⟨(R u84 Z1035 84),Z4931,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1840 u44 44),Z5577,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2617 113),Z6612,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z347 u72 72),Z4098,Z7625,(R Z347 u72 72)⟩,⟨(R u93 Z1287 93),Z5090,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u8 Z2048 8),Z5700,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2868,(R Z6805 u64 64),Z2868,Z2868⟩⟩,⟨⟨Z539,Z4246,(R Z7790 u64 64),Z539⟩,⟨(R Z1434 u20 20),Z5224,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R (R u108 Z2291 108) u124 124),Z5962,(R (R u108 Z2291 108) u124 124),(R (R u108 Z2291 108) u124 124)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7004,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4559 u39 39) u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1565 29),Z5448,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2469,Z6274,Z2469,Z2469⟩,⟨Z3495,Z7209,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,Z7495,(R u65 Z127 65)⟩,⟨(R Z1118 u24 24),Z4973,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u108 Z1859 108),Z5606,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2714 113),Z6681,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z4136,Z7710,(R (R u8 Z376 8) u24 24)⟩,⟨Z1345,Z5120,Z1345,Z1345⟩,⟨(R u109 Z2122 109),Z5745,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u88 Z2886 88),Z6840,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨Z559,Z4363,Z7815,Z559⟩,⟨(R u29 Z1473 29),Z5247,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2316 109),Z6006,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u63 Z3229 63),Z7054,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4603,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u88 Z1643 88),(R (R Z5483 u39 39) u103 103),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2512 113),(R Z6400 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3563,Z7257,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3641,(R Z7292 u64 64),(R u65 Z29 65)⟩,⟨(R u84 Z920 84),Z4666,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1752,Z5527,Z1752,Z1752⟩,⟨(R u113 Z2550 113),(R Z6532 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3880,Z7537,(R u65 Z227 65)⟩,⟨(R Z1170 u24 24),Z5017,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1949,Z5643,Z1949,Z1949⟩,⟨Z2778,Z6744,Z2778,Z2778⟩⟩,⟨⟨Z489,Z4184,(R Z7740 u64 64),Z489⟩,⟨Z1382,Z5153,Z1382,Z1382⟩,⟨Z2187,Z5796,Z2187,Z2187⟩,⟨Z2991,Z6869,Z2991,Z2991⟩⟩,⟨⟨(R u108 Z600 108),Z4470,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u93 Z1499 93),Z5280,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2337 45),Z6084,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3326,Z7126,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3708,Z7353,(R u65 Z62 65)⟩,⟨(R u84 Z1018 84),Z4914,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1818,Z5557,Z1818,Z1818⟩,⟨(R u49 Z2589 49),Z6578,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z293,Z4078,(R Z7587 u64 64),Z293⟩,⟨(R u88 (R u84 Z1232 84) 88),Z5061,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z1972,Z5670,Z1972,Z1972⟩,⟨(R (R Z2837 u103 103) u127 127),Z6769,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z510,(R (R Z4224 u39 39) u103 103),(R Z7768 u64 64),Z510⟩,⟨Z1411,Z5185,Z1411,Z1411⟩,⟨Z2241,(R (R Z5833 u39 39) u103 103),Z2241,Z2241⟩,⟨(R (R Z3048 u124 124) u127 127),Z6948,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z696,Z4530,Z696,Z696⟩,⟨(R u93 Z1531 93),Z5308,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2386 45),Z6204,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3418,Z7167,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3761,Z7386,(R u1 Z99 1)⟩,⟨(R u29 Z1056 29),Z4953,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1847,Z5588,Z1847,Z1847⟩,⟨(R u60 Z2645 60),(R Z6628 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4106,Z7688,(R (R Z351 u72 72) u103 103)⟩,⟨Z1307,Z5097,Z1307,Z1307⟩,⟨Z2067,Z5718,Z2067,Z2067⟩,⟨(R u88 Z2873 88),Z6815,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z544,Z4326,(R Z7796 u64 64),Z544⟩,⟨(R u84 Z1444 84),Z5229,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2297 45),Z5974,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3179 u61 61) u64 64),Z7013,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4567,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5456 u39 39) u103 103),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u108 Z2478 108),(R Z6292 u64 64),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3501,Z7240,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z141,Z3830,Z7512,Z141⟩,⟨(R u88 Z1124 88),Z4981,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u108 Z1864 108),Z5613,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2734,(R Z6688 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z434 65),Z4152,Z7721,(R u65 Z434 65)⟩,⟨Z1353,Z5127,Z1353,Z1353⟩,⟨(R Z2157 u44 44),(R (R Z5761 u39 39) u103 103),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u49 Z2908 49),Z6845,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z563,Z4395,(R Z7836 u64 64),Z563⟩,⟨(R (R u29 Z1483 29) u61 61),Z5252,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2320 109),Z6014,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7064,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R (R Z4624 u39 39) u103 103),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5489,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2516 113),Z6420,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3575,Z7266,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3594,(R Z7271 u64 64),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4631 u39 39) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5501,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2521 113),Z6444,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z176,Z3861,Z7520,Z176⟩,⟨(R u88 Z1133 88),Z4992,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z1920 u103 103),Z5623,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2750,(R Z6705 u64 64),Z2750,Z2750⟩⟩,⟨⟨Z455,(R (R Z4160 u39 39) u103 103),(R Z7726 u64 64),Z455⟩,⟨Z1358,Z5132,Z1358,Z1358⟩,⟨(R u108 Z2164 108),Z5770,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2946,Z6851,Z2946,Z2946⟩⟩,⟨⟨Z568,Z4434,(R Z7841 u64 64),Z568⟩,⟨(R u93 Z1488 93),Z5259,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2325 109),Z6024,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3310,Z7085,Z3310,Z3310⟩⟩⟩,⟨⟨⟨Z35,Z3651,Z7312,Z35⟩,⟨(R Z959 u20 20),Z4688,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1762,Z5537,Z1762,Z1762⟩,⟨(R u113 Z2555 113),Z6546,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z247,Z3885,Z7543,Z247⟩,⟨(R u88 Z1177 88),(R (R Z5031 u39 39) u103 103),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1956,(R (R Z5655 u39 39) u103 103),Z1956,Z1956⟩,⟨Z2784,Z6754,Z2784,Z2784⟩⟩,⟨⟨Z498,Z4202,Z7746,Z498⟩,⟨Z1396,Z5160,Z1396,Z1396⟩,⟨(R Z2212 u44 44),Z5807,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2998 u124 124),(R Z6877 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4492,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1504 29),(R (R Z5287 u39 39) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2358 109),Z6138,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3339,(R Z7136 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3719,Z7362,(R u65 Z67 65)⟩,⟨(R u84 Z1025 84),Z4922,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1825,(R (R Z5564 u39 39) u103 103),Z1825,Z1825⟩,⟨(R u113 Z2604 113),Z6592,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z298,Z4086,Z7607,Z298⟩,⟨(R u88 Z1242 88),Z5066,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2030,(R (R Z5681 u39 39) u103 103),Z2030,Z2030⟩,⟨Z2843,Z6776,Z2843,Z2843⟩⟩,⟨⟨Z522,Z4231,Z7774,Z522⟩,⟨(R u60 Z1417 60),(R (R Z5214 u39 39) u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u108 Z2275 108),Z5855,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u60 Z3056 60),Z6955,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z721 u80 80),Z4536,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1536 93),Z5433,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2412 109),(R Z6230 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3463,Z7177,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3774,(R Z7394 u64 64),(R u1 Z104 1)⟩,⟨Z1091,Z4961,Z1091,Z1091⟩,⟨(R u108 Z1852 108),Z5596,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u84 Z2673 84),Z6668,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4122,Z7699,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1323,(R (R Z5107 u39 39) u103 103),Z1323,Z1323⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z5726 u39 39) u103 103),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2878,Z6833,Z2878,Z2878⟩⟩,⟨⟨Z550,(R (R Z4340 u39 39) u103 103),(R Z7807 u64 64),Z550⟩,⟨(R u84 Z1453 84),Z5237,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2303 45),Z5988,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3195,(R Z7026 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u16 Z784 16),Z4583,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1591 93),Z5466,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2505 49),Z6372,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3528,(R Z7247 u64 64),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,Z7281,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4636 u39 39) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1723,Z5515,Z1723,Z1723⟩,⟨(R u49 Z2525 49),Z6504,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3873,Z7529,(R u84 Z183 84)⟩,⟨Z1139,Z5002,Z1139,Z1139⟩,⟨Z1936,(R (R Z5628 u39 39) u103 103),Z1936,Z1936⟩,⟨Z2768,(R Z6710 u64 64),Z2768,Z2768⟩⟩,⟨⟨Z472,Z4170,(R Z7731 u64 64),Z472⟩,⟨Z1368,Z5139,Z1368,Z1368⟩,⟨(R u108 Z2174 108),Z5781,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u60 Z2959 60),(R Z6855 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u16 Z576 16),Z4444,Z7846,(R u16 Z576 16)⟩,⟨(R u93 Z1492 93),Z5263,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2330 45),Z6030,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3314 u127 127),Z7092,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3671,(R Z7319 u64 64),(R u1 Z39 1)⟩,⟨(R u84 Z969 84),Z4715,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1789,Z5545,Z1789,Z1789⟩,⟨Z2574,Z6560,Z2574,Z2574⟩⟩,⟨⟨(R u8 Z263 8),Z4054,(R Z7556 u64 64),(R u8 Z263 8)⟩,⟨(R u88 Z1182 88),Z5042,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1962,Z5659,Z1962,Z1962⟩,⟨(R u63 Z2796 63),Z6759,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z502,Z4210,Z7757,Z502⟩,⟨Z1403,(R (R Z5166 u39 39) u103 103),Z1403,Z1403⟩,⟨(R u108 Z2220 108),(R (R Z5819 u39 39) u103 103),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z6883 u64 64),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4519,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1508 29),Z5293,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2362 109),Z6156,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3353,Z7149,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,Z7371,(R u65 Z71 65)⟩,⟨(R u88 (R u84 Z1032 84) 88),Z4927,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1834,Z5570,Z1834,Z1834⟩,⟨(R u113 Z2614 113),Z6606,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z308 8),Z4094,(R Z7611 u64 64),(R u8 Z308 8)⟩,⟨(R u29 Z1255 29),Z5071,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u8 Z2045 8),Z5688,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6797,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z533,Z4238,Z7785,Z533⟩,⟨(R u60 Z1426 60),Z5218,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u108 Z2283 108),Z5956,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6987,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z750,Z4555,Z750,Z750⟩,⟨(R u29 Z1556 29),Z5439,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6256,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3489,Z7204,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3800,Z7491,(R u65 Z118 65)⟩,⟨Z1114,Z4968,Z1114,Z1114⟩,⟨Z1856,Z5601,Z1856,Z1856⟩,⟨(R u49 Z2694 49),Z6676,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u8 Z366 8),Z4131,Z7707,(R u8 Z366 8)⟩,⟨Z1336,Z5116,Z1336,Z1336⟩,⟨Z2083,Z5733,Z2083,Z2083⟩,⟨Z2883,Z6837,Z2883,Z2883⟩⟩,⟨⟨Z556,Z4355,Z7812,Z556⟩,⟨(R u29 Z1469 29),Z5242,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2313 109),Z5996,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3207,(R Z7035 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4595,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5476,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2509 113),Z6388,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3538,Z7252,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,(R Z7286 u64 64),(R u65 Z26 65)⟩,⟨(R Z906 u20 20),Z4650,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1749,(R (R Z5524 u39 39) u103 103),Z1749,Z1749⟩,⟨(R u49 Z2531 49),Z6520,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3877,Z7534,(R u1 Z195 1)⟩,⟨Z1161,Z5010,Z1161,Z1161⟩,⟨Z1946,Z5634,Z1946,Z1946⟩,⟨Z2775,Z6729,Z2775,Z2775⟩⟩,⟨⟨Z483,Z4176,Z7736,Z483⟩,⟨Z1376,Z5146,Z1376,Z1376⟩,⟨(R u108 Z2178 108),(R (R Z5791 u39 39) u103 103),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2979,Z6860,Z2979,Z2979⟩⟩,⟨⟨Z593,Z4454,(R Z7850 u64 64),Z593⟩,⟨(R u93 Z1496 93),(R (R Z5277 u39 39) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2334 45),Z6070,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3319,(R Z7106 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3689,Z7349,(R u1 Z43 1)⟩,⟨Z979,Z4911,Z979,Z979⟩,⟨(R Z1814 u103 103),(R (R Z5551 u39 39) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2579 49),(R Z6568 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z283,Z4066,Z7564,Z283⟩,⟨(R u88 (R u84 Z1228 84) 88),Z5058,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z1968,Z5666,Z1968,Z1968⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z6763 u64 64),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z507,Z4219,(R Z7765 u64 64),Z507⟩,⟨Z1408,Z5174,Z1408,Z1408⟩,⟨(R u108 Z2224 108),(R (R Z5826 u39 39) u103 103),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3045,Z6915,Z3045,Z3045⟩⟩,⟨⟨(R u16 Z682 16),Z4526,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1528 93),Z5299,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2382,Z6184,Z2382,Z2382⟩,⟨Z3412,(R Z7162 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3758,Z7375,(R u1 Z90 1)⟩,⟨(R u84 Z1039 84),Z4932,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1842 u44 44),Z5579,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2626,Z6620,Z2626,Z2626⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4099,(R Z7626 u64 64),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1292 93),Z5093,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u8 Z2049 8),(R (R Z5709 u39 39) u103 103),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u88 Z2870 88),Z6809,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z541,Z4247,(R Z7793 u64 64),Z541⟩,⟨Z1440,Z5226,Z1440,Z1440⟩,⟨(R (R u108 Z2292 108) u124 124),Z5964,(R (R u108 Z2292 108) u124 124),(R (R u108 Z2292 108) u124 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7010,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4560 u39 39) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5449,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u108 Z2472 108),Z6284,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3496,Z7221,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3826,Z7497,(R u65 Z128 65)⟩,⟨(R Z1119 u24 24),Z4974,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1860,Z5610,Z1860,Z1860⟩,⟨(R u113 Z2719 113),Z6682,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z406,Z4147,(R Z7711 u64 64),Z406⟩,⟨Z1347,Z5122,Z1347,Z1347⟩,⟨Z2133,Z5748,Z2133,Z2133⟩,⟨Z2887,Z6842,Z2887,Z2887⟩⟩,⟨⟨Z560,Z4378,(R Z7816 u64 64),Z560⟩,⟨(R u29 Z1474 29),Z5249,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2317 109),Z6008,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7055,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4608,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u88 Z1647 88),(R (R Z5484 u39 39) u103 103),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2513 113),Z6408,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3564,Z7259,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3642,Z7307,(R u65 Z30 65)⟩,⟨(R u84 Z923 84),Z4667,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1756,Z5532,Z1756,Z1756⟩,⟨(R u113 Z2551 113),Z6534,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3881,(R Z7538 u64 64),(R u65 Z232 65)⟩,⟨(R Z1171 u24 24),(R (R Z5021 u39 39) u103 103),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1950,Z5645,Z1950,Z1950⟩,⟨Z2780,Z6746,Z2780,Z2780⟩⟩,⟨⟨Z491,Z4194,Z7742,Z491⟩,⟨Z1383,Z5155,Z1383,Z1383⟩,⟨Z2189,Z5797,Z2189,Z2189⟩,⟨(R Z2993 u124 124),Z6872,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u108 Z601 108),Z4471,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1500,Z5281,Z1500,Z1500⟩,⟨(R u45 Z2338 45),Z6092,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3328,(R Z7127 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3710,Z7354,(R u65 Z63 65)⟩,⟨(R u88 (R u84 Z1020 84) 88),Z4915,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1819,(R (R Z5559 u39 39) u103 103),Z1819,Z1819⟩,⟨(R u49 Z2590 49),Z6580,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z294 u72 72),Z4079,Z7589,(R Z294 u72 72)⟩,⟨(R u88 (R u84 Z1234 84) 88),Z5062,(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨Z1973,(R (R Z5672 u39 39) u103 103),Z1973,Z1973⟩,⟨(R (R Z2838 u103 103) u127 127),Z6770,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z511,Z4226,Z7770,Z511⟩,⟨Z1412,Z5188,Z1412,Z1412⟩,⟨(R u108 Z2269 108),Z5843,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3049 u124 124),Z6949,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z714,Z4531,Z714,Z714⟩,⟨(R u93 Z1532 93),(R (R Z5423 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6212,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3422,(R Z7169 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3762,(R Z7387 u64 64),(R u1 Z100 1)⟩,⟨(R u93 Z1070 93),Z4954,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1848,Z5591,Z1848,Z1848⟩,⟨(R Z2651 u20 20),Z6654,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z352 u103 103),Z4107,Z7689,(R Z352 u103 103)⟩,⟨Z1309,Z5098,Z1309,Z1309⟩,⟨Z2068,Z5720,Z2068,Z2068⟩,⟨Z2874,(R Z6817 u64 64),Z2874,Z2874⟩⟩,⟨⟨Z545,Z4327,Z7803,Z545⟩,⟨Z1445,Z5230,Z1445,Z1445⟩,⟨(R u45 Z2298 45),Z5976,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7014,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u16 Z780 16),Z4568,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1580 93),Z5459,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2485 u80 80),Z6360,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3503,Z7242,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3854,Z7513,(R u8 Z154 8)⟩,⟨(R u88 Z1125 88),(R (R Z4983 u39 39) u103 103),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1867,Z5615,Z1867,Z1867⟩,⟨Z2737,Z6692,Z2737,Z2737⟩⟩,⟨⟨(R u65 Z440 65),Z4155,(R Z7722 u64 64),(R u65 Z440 65)⟩,⟨Z1354,Z5128,Z1354,Z1354⟩,⟨(R Z2158 u44 44),(R (R Z5762 u39 39) u103 103),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u113 Z2921 113),Z6846,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z564,Z4422,Z7837,Z564⟩,⟨(R u93 Z1484 93),Z5253,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2321 109),Z6016,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7066,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4626 u39 39) u103 103),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5492,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2517 113),Z6428,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3579,Z7267,Z3579,Z3579⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34027 ok34027)
