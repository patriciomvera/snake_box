import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s43684 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 1062957276547874884) (lf 57349)) (node (lf 130303739125901) (lf 112161125564492) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040845455) (lf 1116987273641721900) (lf 16040845455) (lf 16040845455)) (node (lf 9298226494919463764140) (lf 138001058480142) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1122313) (lf 3277173) (lf 9076870070726705397868) (lf 1122313)) (node (lf 103915996881045) (lf 1080958476085461022) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526963769431) (lf 819754094670823476) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980549875) (lf 1130512371275055172) (lf 16980549875) (lf 16980549875))) (node (node (lf 1220755) (lf 138546787147806) (lf 1220755) (lf 1220755)) (node (lf 8389140541) (lf 1117024657037197342) (lf 8389140541) (lf 8389140541)) (node (lf 1876163) (lf 9371909859828724056118) (lf 1876163) (lf 1876163)) (node (lf 136905775456473) (lf 140749837500424) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1368103) (lf 918833285130903604) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 9371909852132142661672) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751488355205487820840) (lf 1080976068271931468) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3219847) (lf 891813891356016662) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1204363) (lf 3178833) (lf 1108015263054217324) (lf 1204363)) (node (lf 61026049810471) (lf 117660831187030) (lf 61026049810471) (lf 61026049810471)) (node (lf 12470512451469747699730) (lf 9297969756748374245422) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 17114718443) (lf 137998642053140) (lf 17114718443) (lf 17114718443))) (node (node (lf 1155085) (lf 3391869) (lf 1155085) (lf 1155085)) (node (lf 101717107957927) (lf 98960341893150) (lf 101717107957927) (lf 101717107957927)) (node (lf 761883) (lf 9298059832039456702516) (lf 761883) (lf 761883)) (node (lf 66528440377431) (lf 140754334302278) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 963870385950048390) (lf 1080956277062172707) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4228309023) (lf 6641611585233067819048) (lf 4228309023) (lf 4228309023)) (node (lf 7047258149) (lf 1144024264971190336) (lf 7047258149) (lf 7047258149)) (node (lf 1024123) (lf 1107960283043332104) (lf 1024123) (lf 1024123))) (node (node (lf 8486322024707362447522) (lf 100062001127478) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729796874249) (lf 8855220876281263800364) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803273) (lf 9298276023513268551766) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195149) (lf 8781623039076013375510) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630814725) (lf 3490139) (lf 140750642348100) (lf 4630814725)) (node (lf 7583834159) (lf 138546787385411) (lf 7583834159) (lf 7583834159)) (node (lf 134154915823812) (lf 1135002771931004974) (lf 134154915823812) (lf 134154915823812)) (node (lf 7584194665) (lf 138001058660388) (lf 7584194665) (lf 7584194665))) (node (node (lf 11610988677) (lf 94568939094046) (lf 11610988677) (lf 11610988677)) (node (lf 101717107974313) (lf 1135007169977434142) (lf 101717107974313) (lf 101717107974313)) (node (lf 1826911) (lf 1144013269855109172) (lf 1826911) (lf 1826911)) (node (lf 140204444672215) (lf 1130537662458789992) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10551960965571011592206) (lf 963864889196724268) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1663171) (lf 819747495453573160) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 1117024657037197376) (lf 15369543845) (lf 15369543845)) (node (lf 1153060609606975724) (lf 1153040261258608652) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 92919941079177) (lf 6442999872) (lf 92919941079177) (lf 92919941079177)) (node (lf 1044953874296258696) (lf 7896026213243641315372) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 9224444023324234301610) (lf 1130485978969063432) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3195173) (lf 891802891542118436) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1543626759) (lf 3228009) (lf 1071975465952673872) (lf 1543626759)) (node (lf 16308920467) (lf 810740295393411102) (lf 16308920467) (lf 16308920467)) (node (lf 122610110881991) (lf 9150548926545760272430) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577896691) (lf 1130531060959739942) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222791) (lf 109964249595934) (lf 11745222791) (lf 11745222791)) (node (lf 417835) (lf 1144024264971190302) (lf 417835) (lf 417835)) (node (lf 1585320401323098192) (lf 7896107283534492270646) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 9372063017957162926262) (lf 675614716265152520) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 88255274414891845003001860) (lf 900815593925050414) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736542807803314182) (lf 7896107275837910876200) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257831) (lf 9371909869724328706120) (lf 15638257831) (lf 15638257831)) (node (lf 9445881521099733975230) (lf 738671708118220820) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3154485291) (lf 963880282359513160) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114947140) (lf 8855337969871575646252) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127639725) (lf 1130493675819008012) (lf 139104127639725) (lf 139104127639725)) (node (lf 3359031) (lf 1044936279760633894) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 90119) (lf 3342661) (lf 1044943977549987910) (lf 90119)) (node (lf 846771849111306380) (lf 1080976068271767619) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130856783528078) (lf 9298239971626505338924) (lf 130856783528078) (lf 130856783528078)) (node (lf 69826438324271) (lf 1130522263255973902) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11342520455) (lf 3228023) (lf 11342520455) (lf 11342520455)) (node (lf 9002857885867424759956) (lf 810743593928343582) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510288969) (lf 9371765743541136310324) (lf 6510288969) (lf 6510288969)) (node (lf 16980582645) (lf 1130533261996294212) (lf 16980582645) (lf 16980582645))) (node (node (lf 1482901) (lf 139651063988254) (lf 1482901) (lf 1482901)) (node (lf 12685058221) (lf 1144050653250650142) (lf 12685058221) (lf 12685058221)) (node (lf 1892547) (lf 1144014369366736950) (lf 1892547) (lf 1892547)) (node (lf 141303956283609) (lf 8560172030501967134728) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 88859811084653856798556166) (lf 98966986031156) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453641) (lf 9150666016837537234984) (lf 44535120453641) (lf 44535120453641)) (node (lf 108807751488355205353373736) (lf 9150666036628746534988) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3350935) (lf 140749837615126) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3277139) (lf 140753998643318) (lf 1597587)) (node (lf 131403384938639) (lf 1117010363385823299) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309215443) (lf 7896026214343152943150) (lf 16309215443) (lf 16309215443)) (node (lf 140203773452463) (lf 1130538756333289492) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9887797121270128132100) (lf 3506557) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 135802102669463) (lf 98962489376798) (lf 135802102669463) (lf 135802102669463)) (node (lf 680011) (lf 8855355988668131672116) (lf 680011) (lf 680011)) (node (lf 69827109511223) (lf 138004682096720) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 5972877321) (lf 1135014319756378152) (lf 5972877321) (lf 5972877321)) (node (lf 8523341855) (lf 7527055300772736909352) (lf 8523341855) (lf 8523341855)) (node (lf 7852564549) (lf 1117004865827602496) (lf 7852564549) (lf 7852564549)) (node (lf 2056435) (lf 9076861008551869251592) (lf 2056435) (lf 2056435))) (node (node (lf 1384489) (lf 1135007172595253302) (lf 1384489) (lf 1384489)) (node (lf 128106595147973) (lf 6715425585324827770924) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150666052579048063176) (lf 1135039055815114848) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3244303) (lf 1153051257046138902) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221568645) (lf 3408225) (lf 972886377069412422) (lf 13221568645)) (node (lf 7583834153) (lf 139651063988320) (lf 7583834153) (lf 7583834153)) (node (lf 134154915709076) (lf 8855337970971087274030) (lf 134154915709076) (lf 134154915709076)) (node (lf 132507192107241) (lf 1130522264732368932) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1171471) (lf 107214061027358) (lf 1171471) (lf 1171471)) (node (lf 101717040857256) (lf 117653516058654) (lf 101717040857256) (lf 101717040857256)) (node (lf 8523604055) (lf 9298276004821570879540) (lf 8523604055) (lf 8523604055)) (node (lf 136905775308983) (lf 1130537662727225452) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1335331) (lf 107213927219244) (lf 1335331) (lf 1335331)) (node (lf 11953832472922519257092) (lf 819747497601056808) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7986815079) (lf 1144050653250650176) (lf 7986815079) (lf 7986815079)) (node (lf 1139548161054703804) (lf 747675608838094862) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 128104447402121) (lf 136350381572160) (lf 128104447402121) (lf 128104447402121)) (node (lf 1679563) (lf 9297978762848117375020) (lf 1679563) (lf 1679563)) (node (lf 68726792478765) (lf 1130511267736879112) (lf 68726792478765) (lf 68726792478765)) (node (lf 3326245) (lf 1071946878650286116) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764917767) (lf 3244397) (lf 1071984262045827152) (lf 4764917767)) (node (lf 11363464594523139899412) (lf 1080956277062172702) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 135804250415255) (lf 1116988373153349678) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007157) (lf 1130538757541249062) (lf 2007157) (lf 2007157))) (node (node (lf 1155209) (lf 117653516083230) (lf 1155209) (lf 1155209)) (node (lf 1548459) (lf 1117004865827602462) (lf 1548459) (lf 1548459)) (node (lf 827459) (lf 9298059833138968330294) (lf 827459) (lf 827459)) (node (lf 66528440393817) (lf 7969732104954111623176) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 125905692598437) (lf 918829986596020270) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503794375) (lf 9298059825442386935848) (lf 15503794375) (lf 15503794375)) (node (lf 16577781959) (lf 1144024264971386952) (lf 16577781959) (lf 16577781959)) (node (lf 141304359002353) (lf 140749837598740) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 15772000427) (lf 109957605818435) (lf 15772000427) (lf 15772000427)) (node (lf 112713566560397) (lf 7896125292435443646508) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057823917) (lf 1130512367516958732) (lf 132507057823917) (lf 132507057823917)) (node (lf 3391803) (lf 1062940778772955174) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1106053) (lf 3260743) (lf 129754720993360) (lf 1106053)) (node (lf 1062952877763625100) (lf 1135019267223158860) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 62127843418185) (lf 6715425586424339398702) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194347) (lf 1130537656418992142) (lf 16175194347) (lf 16175194347))) (node (node (lf 900812293645844612) (lf 3342711) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1499191) (lf 918829986595848222) (lf 1499191) (lf 1499191)) (node (lf 14564384969) (lf 98962489475124) (lf 14564384969) (lf 14564384969)) (node (lf 16712114357) (lf 140754334285892) (lf 16712114357) (lf 16712114357))) (node (node (lf 5838725143) (lf 107213658521640) (lf 5838725143) (lf 5838725143)) (node (lf 16980091053) (lf 6715389554328785485864) (lf 16980091053) (lf 16980091053)) (node (lf 1925283) (lf 9372062982216054931510) (lf 1925283) (lf 1925283)) (node (lf 136905641107641) (lf 7969885227341442498568) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 96218610196615) (lf 100066497396790) (lf 96218610196615) (lf 96218610196615)) (node (lf 48933703852101) (lf 9372080988917983051816) (lf 48933703852101) (lf 48933703852101)) (node (lf 136904835915977) (lf 9372081008709192351820) (lf 136904835915977) (lf 136904835915977)) (node (lf 3547567) (lf 1153029266813255702) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 3408215) (lf 9002902928456405270596) (lf 1409359877)) (node (lf 1071961176664260750) (lf 1144031961552699459) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14564352149) (lf 9297978763947629002798) (lf 14564352149) (lf 14564352149)) (node (lf 1974385) (lf 1130511268676403222) (lf 1974385) (lf 1974385))) (node (node (lf 13758472331) (lf 3408255) (lf 13758472331) (lf 13758472331)) (node (lf 135802505322663) (lf 1144013269854748702) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056415) (lf 963869282746941492) (lf 2056415) (lf 2056415)) (node (lf 65428660084791) (lf 1130531064315183192) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 153937533648904) (lf 810742501865848876) (lf 153937533648904) (lf 153937533648904)) (node (lf 139650796011694) (lf 9150368779262130241576) (lf 139650796011694) (lf 139650796011694)) (node (lf 16443580645) (lf 1080981565829988416) (lf 16443580645) (lf 16443580645)) (node (lf 14020088513050675347548) (lf 828752500785184780) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2751782921) (lf 109964249595968) (lf 2751782921) (lf 2751782921)) (node (lf 128106595147913) (lf 7896017206044386557996) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052579047833768) (lf 1144052852273938528) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3490073) (lf 747687703466000420) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 1107994367903793222) (lf 11074183301)) (node (lf 1466419) (lf 1135043456478969976) (lf 1466419) (lf 1466419)) (node (lf 65426915254295) (lf 7896125293534955274286) (lf 65426915254295) (lf 65426915254295)) (node (lf 1153054011731837160) (lf 1130537657895387172) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1215997189164187654) (lf 100066497314846) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 136351858458792) (lf 138546787123230) (lf 136351858458792) (lf 136351858458792)) (node (lf 17114587351) (lf 918834384642506806) (lf 17114587351) (lf 17114587351)) (node (lf 140204310323415) (lf 1130538762373087342) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1368227) (lf 1135001675037114412) (lf 1368227) (lf 1368227)) (node (lf 13758963909) (lf 9371765736944066543656) (lf 13758963909) (lf 13758963909)) (node (lf 7449927751) (lf 8855355999663247949896) (lf 7449927751) (lf 7449927751)) (node (lf 14093884496544902398014) (lf 882783597659455502) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 128105521160329) (lf 138546787147840) (lf 128105521160329) (lf 128105521160329)) (node (lf 1663115) (lf 94564442964012) (lf 1663115) (lf 1663115)) (node (lf 68726792429645) (lf 1130531058946473992) (lf 68726792429645) (lf 68726792429645)) (node (lf 3309863) (lf 8560262117887677497380) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208302727) (lf 3244399) (lf 140753326932048) (lf 11208302727)) (node (lf 101716973740197) (lf 783720896249823262) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061571270) (lf 9298239972726016966702) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329300533) (lf 16845832272) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10134659219) (lf 13087014942) (lf 10134659219) (lf 10134659219)) (node (lf 2056383) (lf 1080981565829988382) (lf 2056383) (lf 2056383)) (node (lf 843843) (lf 8855355989767643299894) (lf 843843) (lf 843843)) (node (lf 1693419988264484952) (lf 7969741112153366380552) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 125906229502117) (lf 95663954616366) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503909063) (lf 8855355982071061905448) (lf 15503909063) (lf 15503909063)) (node (lf 1908841) (lf 9298276015816687157320) (lf 1908841) (lf 1908841)) (node (lf 1157564759124410608) (lf 1062930883168305172) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 1417261) (lf 1117002666804314179) (lf 1417261) (lf 1417261)) (node (lf 129756131049612) (lf 9298077842039919706156) (lf 129756131049612) (lf 129756131049612)) (node (lf 139104127590605) (lf 1130533258238197772) (lf 139104127590605) (lf 139104127590605)) (node (lf 3350935) (lf 9002983976757023670310) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3375437) (lf 1108004267937939544) (lf 1138823)) (node (lf 3154436111) (lf 1144026463994478659) (lf 3154436111) (lf 3154436111)) (node (lf 1513271053890756684) (lf 7896017207143898185774) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 132507192058031) (lf 1130494775867523092) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11476770955) (lf 3539321) (lf 11476770955) (lf 11476770955)) (node (lf 11437512784544503578646) (lf 1116988373152940062) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136354006221000) (lf 1144013269854847028) (lf 136354006221000) (lf 136354006221000)) (node (lf 16443547829) (lf 1130533262130511942) (lf 16443547829) (lf 16443547829))) (node (node (lf 118209782145159) (lf 918841537642201128) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362592303) (lf 7895981175048344272936) (lf 4362592303) (lf 4362592303)) (node (lf 1876069) (lf 109957605818432) (lf 1876069) (lf 1876069)) (node (lf 136904835801273) (lf 972852292208951304) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 100617059360903) (lf 963870386754863158) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166948361) (lf 7379481350381815316524) (lf 48933166948361) (lf 48933166948361)) (node (lf 132506789388457) (lf 1144031961552781398) (lf 132506789388457) (lf 132506789388457)) (node (lf 3227913) (lf 1062931982679932950) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483134469) (lf 3277145) (lf 1062957271447371844) (lf 2483134469)) (node (lf 4362461229) (lf 136350381572192) (lf 4362461229) (lf 4362461229)) (node (lf 16443449541) (lf 963865983540789294) (lf 16443449541) (lf 16443449541)) (node (lf 62129856913489) (lf 1130534358420930582) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13758472325) (lf 3539327) (lf 13758472325) (lf 13758472325)) (node (lf 9076653869361651925142) (lf 963870381587218462) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 137453853360330) (lf 9371909858729212428340) (lf 137453853360330) (lf 137453853360330)) (node (lf 140204444672243) (lf 1130538760896692312) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1548437) (lf 900814488306475052) (lf 1548437) (lf 1548437)) (node (lf 614467) (lf 810740298346299432) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 131948912312384) (lf 15906676933) (lf 15906676933)) (node (lf 114852565098911132447113276) (lf 101164465651724) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 7046766629) (lf 112163272884288) (lf 7046766629) (lf 7046766629)) (node (lf 128107668906121) (lf 9297969755648862617644) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726091) (lf 9372081032898448162936) (lf 15906726091) (lf 15906726091)) (node (lf 3440927) (lf 1044936279626416164) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1006706695) (lf 3260771) (lf 1153040265150922822) (lf 1006706695)) (node (lf 12148170899) (lf 1144052852273938499) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151126) (lf 9298077843139431333934) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140753663541480) (lf 1130511269750145062) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 11745222791) (lf 4496818206) (lf 11745222791) (lf 11745222791)) (node (lf 1007677) (lf 109957605818398) (lf 1007677) (lf 1007677)) (node (lf 12986944728738600517712) (lf 1116992771199598646) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9372063017957968363734) (lf 140754334695542) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 29140078370853) (lf 95661806960675) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412634141899923931268) (lf 92365419708456) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6912794663) (lf 963880277863219272) (lf 6912794663) (lf 6912794663)) (node (lf 141304358953151) (lf 140747018469390) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 8560118005452542083208) (lf 139651063988288) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 59928820162629) (lf 1144008871808335916) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091627) (lf 1130538755527983112) (lf 139104396091627) (lf 139104396091627)) (node (lf 3244337) (lf 9076861023945032040484) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13355835527) (lf 3457393) (lf 9076861052532334362712) (lf 13355835527)) (node (lf 134702859493557) (lf 900814488306286622) (lf 134702859493557) (lf 134702859493557)) (node (lf 9076798002144061472918) (lf 9372080992216517935150) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13724936103172250566708) (lf 138004682702958) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 945853788350218387) (lf 136350381572126) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1126004373065187498) (lf 131948912312350) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 106994141370981130044981282) (lf 963870382258569270) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 136905775554745) (lf 891813890416492552) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 8412526040113757855906) (lf 1144009973803499566) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8486466154191170060422) (lf 963862685677174824) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642313) (lf 8855401037858544992332) (lf 66528037642313) (lf 66528037642313)) (node (lf 141304157634800) (lf 738672807629848598) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 7315234829) (lf 1144024269602144328) (lf 7315234829) (lf 7315234829)) (node (lf 13624729743) (lf 9150548925446248644652) (lf 13624729743) (lf 13624729743)) (node (lf 9298240007368016167116) (lf 140754333827084) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3506497) (lf 891820490707484740) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 90117) (lf 3227973) (lf 140750643200068) (lf 90117)) (node (lf 103915460010125) (lf 112156629106755) (lf 103915460010125) (lf 103915460010125)) (node (lf 130856783528134) (lf 1135001672419639340) (lf 130856783528134) (lf 130856783528134)) (node (lf 9298240007367613317292) (lf 1130511268139532302) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 4899020807) (lf 3309941) (lf 9076897092324469669996) (lf 4899020807)) (node (lf 134702322458773) (lf 1116987273641295902) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288983) (lf 8855256909476329340980) (lf 6510288983) (lf 6510288983)) (node (lf 139104664576181) (lf 138001863278660) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12147925139) (lf 138551552344094) (lf 12147925139) (lf 12147925139)) (node (lf 4094074925) (lf 1135039055815114782) (lf 4094074925) (lf 4094074925)) (node (lf 1876131) (lf 1080963973644025910) (lf 1876131) (lf 1876131)) (node (lf 136905775456441) (lf 7305793433487435923464) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 30239724216359) (lf 963869282075574307) (lf 30239724216359) (lf 30239724216359)) (node (lf 40136939708425) (lf 1080956277062631464) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807456308923179341512744) (lf 1117004865827766348) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3293443) (lf 972878684648833046) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335435) (lf 3211601) (lf 140753327554668) (lf 1335435)) (node (lf 61026049777679) (lf 1080981565829988387) (lf 61026049777679) (lf 61026049777679)) (node (lf 1761491) (lf 9371756733043346669614) (lf 1761491) (lf 1761491)) (node (lf 140203773485231) (lf 1130531059751780372) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1206988890263601156) (lf 3416479) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 105015777091751) (lf 900818886352863262) (lf 105015777091751) (lf 105015777091751)) (node (lf 778315) (lf 9371846808334429126708) (lf 778315) (lf 778315)) (node (lf 66528440377399) (lf 138003205521488) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 117659959222406) (lf 1080956280485314600) (lf 117659959222406) (lf 117659959222406)) (node (lf 8523341879) (lf 6715398561528040243240) (lf 8523341879) (lf 8523341879)) (node (lf 7852630117) (lf 963882476215304256) (lf 7852630117) (lf 7852630117)) (node (lf 1040507) (lf 140746615816200) (lf 1040507) (lf 1040507))) (node (node (lf 8486285992611741450374) (lf 107214598307894) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57730333745161) (lf 9150368781461153497132) (lf 57730333745161) (lf 57730333745161)) (node (lf 136905372803241) (lf 9372062999808240975958) (lf 136905372803241) (lf 136905372803241)) (node (lf 3244301) (lf 1153040261929697302) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9463472261) (lf 3539291) (lf 8560262135479863541828) (lf 9463472261)) (node (lf 4362444841) (lf 138551552344160) (lf 4362444841) (lf 4362444841)) (node (lf 118761350267028) (lf 1144009971319963694) (lf 118761350267028) (lf 118761350267028)) (node (lf 7584194641) (lf 1130511269615927332) (lf 7584194641) (lf 7584194641))) (node (node (lf 13758472325) (lf 94562496643102) (lf 13758472325) (lf 13758472325)) (node (lf 136901614297269) (lf 1144014369366392862) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510338135) (lf 9150666023434607001652) (lf 6510338135) (lf 6510338135)) (node (lf 140204444672183) (lf 1130538761970434152) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10551960982613777399830) (lf 963864884029186092) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1728707) (lf 7379517376979811090472) (lf 1728707) (lf 1728707)) (node (lf 9003074085041038983332) (lf 1135039055815114816) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 9445872513900345131196) (lf 9076861010750892507148) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 128104447402149) (lf 13087014976) (lf 128104447402149) (lf 128104447402149)) (node (lf 1044953874296242312) (lf 819749696624312364) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1941613) (lf 1130493675550572552) (lf 1941613) (lf 1941613)) (node (lf 3227941) (lf 972867685371740196) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617368583) (lf 3309929) (lf 1108004263508508752) (lf 2617368583)) (node (lf 8929043885775664726162) (lf 92363272028190) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 122610110881943) (lf 9298122879135705120814) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577880275) (lf 1130533259983028262) (lf 16577880275) (lf 16577880275))) (node (node (lf 9597722761) (lf 112161125400606) (lf 9597722761) (lf 9597722761)) (node (lf 94905178124558540946620442) (lf 963882476215304222) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 843877) (lf 900819987475267638) (lf 843877) (lf 843877)) (node (lf 9372058511608756486326) (lf 1153003977105915912) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 88255274414894044026257412) (lf 900827139535339566) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217821732469624815622) (lf 900812290893873192) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577847527) (lf 1080973869248675912) (lf 16577847527) (lf 16577847527)) (node (lf 9445881521099197104318) (lf 891813891221798932) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 3020251147) (lf 963880277192015939) (lf 3020251147) (lf 3020251147)) (node (lf 100344827939109294114947084) (lf 9150485875051465343020) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307900154029) (lf 1130494775330652172) (lf 130307900154029) (lf 130307900154029)) (node (lf 3408183) (lf 140749837746214) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 286727) (lf 3162439) (lf 140750777417798) (lf 286727)) (node (lf 1062952877763674276) (lf 1080976073842098252) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130856783495310) (lf 9372026947921477763116) (lf 130856783495310) (lf 130856783495310)) (node (lf 110621361578709332567834670) (lf 1130531059349127182) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 13490004103) (lf 3252619) (lf 13490004103) (lf 13490004103)) (node (lf 9002839869819446395028) (lf 819750793317302302) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8120967257) (lf 900818886352961588) (lf 8120967257) (lf 8120967257)) (node (lf 139104933028021) (lf 1130534361507938372) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1237015) (lf 774711505823563816) (lf 1237015) (lf 1237015)) (node (lf 1548469) (lf 1144052852273938462) (lf 1548469) (lf 1548469)) (node (lf 1892515) (lf 9150666024534118629430) (lf 1892515) (lf 1892515)) (node (lf 141303956283577) (lf 9002893888271801679880) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 88859811120682653817520134) (lf 98962489499700) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57730333745223) (lf 9298239969427482083368) (lf 57730333745223) (lf 57730333745223)) (node (lf 136905372803303) (lf 9298239989218691383372) (lf 136905372803303) (lf 136905372803303)) (node (lf 3416479) (lf 882787995705966614) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7158066364012550996100) (lf 3293523) (lf 891820483728162884) (lf 7158066364012550996100)) (node (lf 855780147877691534) (lf 1117010368419266646) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430134419) (lf 819750796135940142) (lf 14430134419) (lf 14430134419)) (node (lf 16040911023) (lf 140754333892628) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155211) (lf 3539325) (lf 1155211) (lf 1155211)) (node (lf 100617327796375) (lf 1080962874132037662) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608356753915930) (lf 9150503893848021368884) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 66528440148023) (lf 138005084799056) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 5972860937) (lf 1144006675268616232) (lf 5972860937) (lf 5972860937)) (node (lf 12819292335) (lf 7895990182247599030312) (lf 12819292335) (lf 12819292335)) (node (lf 7852564517) (lf 1135019264605519936) (lf 7852564517) (lf 7852564517)) (node (lf 2056427) (lf 1153051256106614792) (lf 2056427) (lf 2056427))) (node (node (lf 2751782949) (lf 1144014371850010678) (lf 2751782949) (lf 2751782949)) (node (lf 110514274869385) (lf 810742495222071340) (lf 110514274869385) (lf 110514274869385)) (node (lf 9150666052579048063144) (lf 1144046255204073568) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3326223) (lf 1153052356557783062) (lf 3326223) (lf 3326223)))) (node (node (node (lf 10000375941) (lf 3440993) (lf 1044943972181082182) (lf 10000375941)) (node (lf 1369155862459154472) (lf 1135039058432458864) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 1761367) (lf 9150485876150976970798) (lf 1761367) (lf 1761367)) (node (lf 141303419363565) (lf 1130531060825522212) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 25840603750411) (lf 98959536447518) (lf 25840603750411) (lf 25840603750411)) (node (lf 136351858475188) (lf 6442975262) (lf 136351858475188) (lf 136351858475188)) (node (lf 6376054815) (lf 9372062981116543303732) (lf 6376054815) (lf 6376054815)) (node (lf 140204310421719) (lf 1130538762238869612) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 303139) (lf 1080958479508570156) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 8855256902879259574312) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274567) (lf 1144052852273938496) (lf 7047274567) (lf 7047274567)) (node (lf 2089087) (lf 1153012773601722382) (lf 2089087) (lf 2089087))) (node (node (lf 101716168319113) (lf 136347495456832) (lf 101716168319113) (lf 101716168319113)) (node (lf 15772262603) (lf 900814488306450476) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930637) (lf 1130512367248523272) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162407) (lf 1098968476817162276) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4765048839) (lf 3309933) (lf 140753058463824) (lf 4765048839)) (node (lf 11363716799950764785700) (lf 1116985074618007582) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 118211661586583) (lf 1135002771931267118) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727597867123) (lf 140754334040102) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9530605704) (lf 117660831105054) (lf 9530605704) (lf 9530605704)) (node (lf 2056381) (lf 1135019264605519902) (lf 2056381) (lf 2056381)) (node (lf 827427) (lf 9371846809433940754486) (lf 827427) (lf 827427)) (node (lf 66528440295513) (lf 1153011673687425032) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 99517145063557) (lf 918841538044854318) (lf 99517145063557) (lf 99517145063557)) (node (lf 13490512007) (lf 9371846801737359360040) (lf 13490512007) (lf 13490512007)) (node (lf 16577781927) (lf 9150666034429723279432) (lf 16577781927) (lf 16577781927)) (node (lf 141304358969585) (lf 882786896194338836) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 11745452171) (lf 109964249792584) (lf 11745452171) (lf 11745452171)) (node (lf 130305886822541) (lf 918828888426643500) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091597) (lf 137998105182220) (lf 139104396091597) (lf 139104396091597)) (node (lf 3440955) (lf 1071947978161913894) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 135252279214160) (lf 1204357)) (node (lf 1433647) (lf 1135019264605519939) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 810743594733699118) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192090799) (lf 1130538755930636302) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1138699) (lf 3375481) (lf 1138699) (lf 1138699)) (node (lf 65424633159703) (lf 963865983540641822) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711885015) (lf 1080962874132135988) (lf 16711885015) (lf 16711885015)) (node (lf 16980549861) (lf 138001997496390) (lf 16980549861) (lf 16980549861))) (node (node (lf 5838921751) (lf 900812295390167080) (lf 5838921751) (lf 5838921751)) (node (lf 2072765) (lf 774711499179786280) (lf 2072765) (lf 2072765)) (node (lf 1990851) (lf 9372080996614564446262) (lf 1990851) (lf 1990851)) (node (lf 141303956185305) (lf 8560181037701221892104) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 127005338443943) (lf 100060054945846) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729796874309) (lf 6641611587432091074604) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835915945) (lf 1080981565830070358) (lf 136904835915945) (lf 136904835915945)) (node (lf 3383707) (lf 8560181045397803286550) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483101701) (lf 3424599) (lf 1153030369411907652) (lf 2483101701)) (node (lf 1071961176664227982) (lf 1144031966183538774) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443400389) (lf 9371765740242601426990) (lf 16443400389) (lf 16443400389)) (node (lf 62129856946281) (lf 1130512368188047382) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 112711552835723) (lf 3441023) (lf 112711552835723) (lf 112711552835723)) (node (lf 135801968320663) (lf 100059853537310) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728715) (lf 8855401024664405458996) (lf 1728715) (lf 1728715)) (node (lf 69826975162455) (lf 1130533263338471512) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 153937533632520) (lf 819749701120606252) (lf 153937533632520) (lf 153937533632520)) (node (lf 175926223028284) (lf 9297942731852075089960) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638241477) (lf 1117010363385823296) (lf 15638241477) (lf 15638241477)) (node (lf 14020088513050675347516) (lf 738667310071709708) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 7046766631) (lf 112155286831139) (lf 7046766631) (lf 7046766631)) (node (lf 128107668906181) (lf 810742497369554988) (lf 128107668906181) (lf 128107668906181)) (node (lf 9150666052578913616040) (lf 9298276037806919712880) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3522841) (lf 7969741127546529169444) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221666949) (lf 3539297) (lf 140750776565830) (lf 13221666949)) (node (lf 3691421747) (lf 1135043453861691459) (lf 3691421747) (lf 3691421747)) (node (lf 65426780905495) (lf 918829987938271278) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153054011731837160) (lf 1130538757407031332) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1215997190170861574) (lf 100060054863902) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 516157) (lf 139646432968734) (lf 516157) (lf 516157)) (node (lf 2089183) (lf 963870381587300406) (lf 2089183) (lf 2089183)) (node (lf 140204310323383) (lf 140754334629998) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1400995) (lf 1144008874291871788) (lf 1400995) (lf 1400995)) (node (lf 15369576645) (lf 900812289283194920) (lf 15369576645) (lf 15369576645)) (node (lf 7449927719) (lf 9150503904843137646664) (lf 7449927719) (lf 7449927719)) (node (lf 14093884496544365527102) (lf 972855590743834638) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 828755251310133384) (lf 138551552344128) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15772246155) (lf 1080958476085624876) (lf 15772246155) (lf 15772246155)) (node (lf 68726792233005) (lf 1130533257969762312) (lf 68726792233005) (lf 68726792233005)) (node (lf 3326247) (lf 1153040262869221412) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355786375) (lf 3285391) (lf 1108016358136594512) (lf 13355786375)) (node (lf 99517816152213) (lf 810742494416699422) (lf 99517816152213) (lf 99517816152213)) (node (lf 8191327264458147414166) (lf 9372026949020989390894) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13724936103172250681444) (lf 138003206307928) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12013707411) (lf 131952334995486) (lf 12013707411) (lf 12013707411)) (node (lf 1466539) (lf 1117010363385823262) (lf 1466539) (lf 1466539)) (node (lf 942187) (lf 9150503894947532996662) (lf 942187) (lf 942187)) (node (lf 1693419988130267224) (lf 8560036922513145774088) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 125905692565637) (lf 107214061436974) (lf 125905692565637) (lf 125905692565637)) (node (lf 14430036103) (lf 9150503887250951602216) (lf 14430036103) (lf 14430036103)) (node (lf 62129454227529) (lf 9372062992111659581512) (lf 62129454227529) (lf 62129454227529)) (node (lf 141304291885304) (lf 1153040261795479572) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 4094009381) (lf 1117002671837872200) (lf 4094009381) (lf 4094009381)) (node (lf 1062962225558880396) (lf 9371864818334892130348) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104127590573) (lf 1130534357749841932) (lf 139104127590573) (lf 139104127590573)) (node (lf 3375425) (lf 1153040263003439142) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204359) (lf 3391821) (lf 140751985377368) (lf 1204359)) (node (lf 7449468967) (lf 1144026468625399884) (lf 7449468967) (lf 7449468967)) (node (lf 1513271053890756680) (lf 810743596881182766) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 17114734831) (lf 138001058529300) (lf 17114734831) (lf 17114734831))) (node (node (lf 13624254603) (lf 3187075) (lf 13624254603) (lf 13624254603)) (node (lf 11437512780695877238806) (lf 1135002771930857502) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 778333) (lf 7896107282434980642868) (lf 778333) (lf 778333)) (node (lf 9298276040563618513076) (lf 1130534361642156102) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 100065692762246) (lf 963877533915988008) (lf 100065692762246) (lf 100065692762246)) (node (lf 4362592287) (lf 774711501327269928) (lf 4362592287) (lf 4362592287)) (node (lf 7315726437) (lf 1080973869248479296) (lf 7315726437) (lf 7315726437)) (node (lf 9445854497302812360920) (lf 1044909887320621064) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 127005875364007) (lf 963870381587324982) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259970569) (lf 7527055302971760164908) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835899593) (lf 9150666042126304673878) (lf 136904835899593) (lf 136904835899593)) (node (lf 3293449) (lf 1071939182068891670) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 1071964470836330564) (lf 4630618117)) (node (lf 7583686701) (lf 136347495694403) (lf 7583686701) (lf 7583686701)) (node (lf 14564237461) (lf 95663954591790) (lf 14564237461) (lf 14564237461)) (node (lf 7584211049) (lf 1130538756467507222) (lf 7584211049) (lf 7584211049))) (node (node (lf 1417357) (lf 10939293760) (lf 1417357) (lf 1417357)) (node (lf 9076626847213796245654) (lf 100062001020958) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321741) (lf 1080962874132398132) (lf 6510321741) (lf 6510321741)) (node (lf 136905775538391) (lf 140754334449752) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1548429) (lf 918828892922937388) (lf 1548429) (lf 1548429)) (node (lf 680003) (lf 8855247895680004816936) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 136347495694400) (lf 15906676901) (lf 15906676901)) (node (lf 141304224719085) (lf 1062950676525318156) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 57727112224777) (lf 117658683621440) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044953874296258756) (lf 9371756731943835041836) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15906726059) (lf 17181925403) (lf 15906726059) (lf 15906726059)) (node (lf 3490079) (lf 1062950678135930916) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1543577607) (lf 3342691) (lf 9076861042636729712710) (lf 1543577607)) (node (lf 16308936883) (lf 1144052856904466556) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038939215052822) (lf 9371864819434403758126) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140753663525096) (lf 1130512369261789222) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1171591) (lf 13086752798) (lf 1171591) (lf 1171591)) (node (lf 516147) (lf 1080973869248479262) (lf 516147) (lf 516147)) (node (lf 1585320401457348696) (lf 1135007169977516086) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9372063017957968363702) (lf 828743704423596040) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 29139809902597) (lf 95668450885678) (lf 29139809902597) (lf 29139809902597)) (node (lf 1630279) (lf 1134999473396121640) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 8855401035659521736776) (lf 16040927463) (lf 16040927463)) (node (lf 141304358887647) (lf 1153040261392826382) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1044936279962468488) (lf 918844280247222307) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535388872717) (lf 7527172396562072010796) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057873101) (lf 140754333794312) (lf 132507057873101) (lf 132507057873101)) (node (lf 3391797) (lf 891813892429758502) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208417415) (lf 3482023) (lf 8781713156148537688168) (lf 11208417415)) (node (lf 101716973625493) (lf 918828887084204062) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 819754092523339828) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104933028083) (lf 138005085356148) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1220629) (lf 136347495456798) (lf 1220629) (lf 1220629)) (node (lf 1548349) (lf 136347495694366) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 8855401025763917086774) (lf 1892581) (lf 1892581)) (node (lf 141303956300009) (lf 101164197216264) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 8412490009117514285188) (lf 1144021519413788718) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 8855401018067335692328) (lf 1646665) (lf 1646665)) (node (lf 66528037642281) (lf 9150548943038434689100) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162371) (lf 7969732112650693017622) (lf 3162371) (lf 3162371))) (node (node (lf 59926403915789) (lf 963882476215304227) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040681615) (lf 9298122878036193493036) (lf 16040681615) (lf 16040681615)) (node (lf 9298240007368016167084) (lf 1130485979371716622) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3522881) (lf 107764488208452) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 286725) (lf 3260741) (lf 108863999836230) (lf 286725)) (node (lf 130304812884133) (lf 112163273048140) (lf 130304812884133) (lf 130304812884133)) (node (lf 122059348295822) (lf 1144008871808598060) (lf 122059348295822) (lf 122059348295822)) (node (lf 1957999) (lf 1130512367651176462) (lf 1957999) (lf 1957999))) (node (node (lf 4899282953) (lf 3162487) (lf 1153056760375722092) (lf 4899282953)) (node (lf 6936804533563976614036) (lf 1135001672419213342) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973401673) (lf 9150404814656219037748) (lf 5973401673) (lf 5973401673)) (node (lf 16443662517) (lf 1130522266879852612) (lf 16443662517) (lf 16443662517))) (node (node (lf 12147925125) (lf 139648916504606) (lf 12147925125) (lf 12147925125)) (node (lf 8389107765) (lf 1144046255204073502) (lf 8389107765) (lf 8389107765)) (node (lf 1925351) (lf 1116992771199860790) (lf 1925351) (lf 1925351)) (node (lf 136905775325369) (lf 882780299124572168) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 88858040197222780681601030) (lf 963869287243235380) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933703852103) (lf 1134999473396383784) (lf 48933703852103) (lf 48933703852103)) (node (lf 108807751456828358694338600) (lf 1135019264605683788) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3318163) (lf 1044936278686892054) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 3244369) (lf 140753461772398) (lf 1597579)) (node (lf 131403384971431) (lf 1080981565829988419) (lf 131403384971431) (lf 131403384971431)) (node (lf 1990867) (lf 819750793988456494) (lf 1990867) (lf 1990867)) (node (lf 16040943791) (lf 1130533258775068692) (lf 16040943791) (lf 16040943791))) (node (node (lf 1207006482449645572) (lf 3441021) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 101717107859607) (lf 918833285130780702) (lf 101717107859607) (lf 101717107859607)) (node (lf 1007711) (lf 7896125296833490157620) (lf 1007711) (lf 1007711)) (node (lf 69827109511271) (lf 138004279394384) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 1543675913) (lf 1080971124227833896) (lf 1543675913) (lf 1543675913)) (node (lf 4228243487) (lf 783718698434543656) (lf 4228243487) (lf 4228243487)) (node (lf 7315693637) (lf 112156629106752) (lf 7315693637) (lf 7315693637)) (node (lf 2072827) (lf 8560262102494514708488) (lf 2072827) (lf 2072827))) (node (node (lf 8486322021408760414342) (lf 1116992774085738550) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99135754527527676485877768) (lf 9297942734051098345516) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789159081) (lf 9372081014206750490710) (lf 132506789159081) (lf 132506789159081)) (node (lf 3162383) (lf 1153049058022850582) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 1153040265016705092) (lf 10000343173)) (node (lf 7583670313) (lf 139648916504672) (lf 7583670313) (lf 7583670313)) (node (lf 134154915823764) (lf 7527172397661583638574) (lf 134154915823764) (lf 134154915823764)) (node (lf 7584161873) (lf 1130512369127571492) (lf 7584161873) (lf 7584161873))) (node (node (lf 112711552835717) (lf 95668450738206) (lf 112711552835717) (lf 112711552835717)) (node (lf 136901614297257) (lf 109955995140126) (lf 136901614297257) (lf 136901614297257)) (node (lf 8523620447) (lf 9298239976024551850036) (lf 8523620447) (lf 8523620447)) (node (lf 136905775440087) (lf 140754334580840) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 10551960982613777399822) (lf 94568939520044) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1613893) (lf 7527091329569755938856) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1144046255204073536) (lf 1892455) (lf 1892455)) (node (lf 1153060609606975676) (lf 828743704826249230) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 101716168335497) (lf 131952334995520) (lf 101716168335497) (lf 101716168335497)) (node (lf 1663051) (lf 8855256905078282829868) (lf 1663051) (lf 1663051)) (node (lf 68727060930667) (lf 1130494775062216712) (lf 68727060930667) (lf 68727060930667)) (node (lf 3260709) (lf 1044925280483409956) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764852231) (lf 3342697) (lf 140751984590928) (lf 4764852231)) (node (lf 1482805) (lf 918826688060915742) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 9371909855430677545006) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880243) (lf 1130534359494672422) (lf 16577880243) (lf 16577880243))) (node (node (lf 1171597) (lf 112155286855710) (lf 1171597) (lf 1171597)) (node (lf 1564861) (lf 112156629106718) (lf 1564861) (lf 1564861)) (node (lf 876645) (lf 8855337975369133785142) (lf 876645) (lf 876645)) (node (lf 2039929) (lf 828752500516749320) (lf 2039929) (lf 2039929))) (node (node (lf 99517413531813) (lf 918829986595848227) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027736550504384708614) (lf 8855337967672552390696) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911047) (lf 1117002666804510792) (lf 16040911047) (lf 16040911047)) (node (lf 9408965512754617893054) (lf 101165002522644) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11745468587) (lf 963880284506996808) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939107644646129676) (lf 9298059827641410191404) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104396091621) (lf 138001058463756) (lf 139104396091621) (lf 139104396091621)) (node (lf 3424567) (lf 882796791798988838) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 286731) (lf 3211591) (lf 118759604551760) (lf 286731)) (node (lf 1062944631225090188) (lf 1117004868713644108) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1071978770662473870) (lf 9372062976718496792620) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13503521126143666995246) (lf 1130533258372415502) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 11342520453) (lf 3277175) (lf 11342520453) (lf 11342520453)) (node (lf 9002857884217955877012) (lf 95661806960670) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120901705) (lf 918833285130879028) (lf 8120901705) (lf 8120901705)) (node (lf 16712114405) (lf 1130537660042870852) (lf 16712114405) (lf 16712114405))) (node (node (lf 2080563219) (lf 783718705078321192) (lf 2080563219) (lf 2080563219)) (node (lf 16980091061) (lf 6420241649148895789096) (lf 16980091061) (lf 16980091061)) (node (lf 1990891) (lf 9298239977124063477814) (lf 1990891) (lf 1990891)) (node (lf 136905641238745) (lf 1153029265873731592) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 88859811120685952352403462) (lf 107214464090164) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964745) (lf 9372026945722454507560) (lf 48933166964745) (lf 48933166964745)) (node (lf 132506789404873) (lf 9298276018015710412876) (lf 132506789404873) (lf 132506789404873)) (node (lf 3449251) (lf 8560172038198548529174) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1089541) (lf 3342675) (lf 7969885260326791331908) (lf 1089541)) (node (lf 1071961176664260774) (lf 1135024764781297750) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309182611) (lf 8855256906177794457646) (lf 16309182611) (lf 16309182611)) (node (lf 17114718383) (lf 1130494776001740822) (lf 17114718383) (lf 17114718383))) (node (node (lf 11610988683) (lf 3359103) (lf 11610988683) (lf 11610988683)) (node (lf 135801968418983) (lf 1116991671687872542) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827027) (lf 9298077846437966217268) (lf 1827027) (lf 1827027)) (node (lf 69826975260759) (lf 138005219033168) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1261056275651919880) (lf 1144021519011135528) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 17114325175) (lf 783718700582027304) (lf 17114325175) (lf 17114325175)) (node (lf 6778560549) (lf 1144026463994478656) (lf 6778560549) (lf 6778560549)) (node (lf 2072701) (lf 828744804203675660) (lf 2072701) (lf 2072701))) (node (node (lf 22542605918217) (lf 109962102112320) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906183) (lf 7379508371979579588652) (lf 128107668906183) (lf 128107668906183)) (node (lf 8855486620552901755048) (lf 1135043453861691488) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3375385) (lf 1153056754604359702) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11074117765) (lf 3473761) (lf 1062958370958999622) (lf 11074117765)) (node (lf 1369155863667130408) (lf 1144046255204073539) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 65426915254343) (lf 9298059828740921819182) (lf 65426915254343) (lf 65426915254343)) (node (lf 141303419363561) (lf 1130533259848810532) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 25840603750407) (lf 98966985670686) (lf 25840603750407) (lf 25840603750407)) (node (lf 1116994424628740264) (lf 131948912050206) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 8523603999) (lf 9372080995515052818484) (lf 8523603999) (lf 8523603999)) (node (lf 140204310421687) (lf 140754334613612) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 319523) (lf 1080971124496269356) (lf 319523) (lf 319523)) (node (lf 11953940559313576148996) (lf 9150404808059149271080) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047274535) (lf 7896125307828606435400) (lf 7047274535) (lf 7047274535)) (node (lf 14093884496544902529118) (lf 891813890819145742) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 128105521160357) (lf 136352529055808) (lf 128105521160357) (lf 128105521160357)) (node (lf 13758980235) (lf 918828887084367916) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930605) (lf 137997836746760) (lf 68727060930605) (lf 68727060930605)) (node (lf 3211559) (lf 1107975676206120996) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9597689991) (lf 3162479) (lf 1071986461069115472) (lf 9597689991)) (node (lf 11363716799950764785684) (lf 1134999473395925022) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 122609976533143) (lf 1144009971320225838) (lf 122609976533143) (lf 122609976533143)) (node (lf 68727329415221) (lf 138001864130628) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1543675923) (lf 10939531294) (lf 1543675923) (lf 1543675923)) (node (lf 1564851) (lf 1144026463994478622) (lf 1564851) (lf 1564851)) (node (lf 876647) (lf 7896125297933001785398) (lf 876647) (lf 876647)) (node (lf 66528306077785) (lf 828753600028393480) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 125906229469349) (lf 963865983540813870) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023060679) (lf 7896125290236420390952) (lf 127008023060679) (lf 127008023060679)) (node (lf 15503777959) (lf 9298239987019668127816) (lf 15503777959) (lf 15503777959)) (node (lf 141304224751857) (lf 891794095449096212) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 15772016811) (lf 1080973874818842696) (lf 15772016811) (lf 15772016811)) (node (lf 129756131049668) (lf 8855355984270085161004) (lf 129756131049668) (lf 129756131049668)) (node (lf 139104396091565) (lf 1130522263121756172) (lf 139104396091565) (lf 139104396091565)) (node (lf 3506491) (lf 140748629082150) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 17181376592) (lf 1335429)) (node (lf 3154468903) (lf 1135019269370642508) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192777) (lf 7379508373079091216430) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735783) (lf 140754333843470) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1006739467) (lf 3424633) (lf 1006739467) (lf 1006739467)) (node (lf 11437260579116744491030) (lf 95663954444318) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 136903762043081) (lf 1116991671687970868) (lf 136903762043081) (lf 136903762043081)) (node (lf 139104664461493) (lf 1130522267014070342) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 47832447049751) (lf 900827139132686376) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564735) (lf 7379472340983537303592) (lf 1564735) (lf 1564735)) (node (lf 1990819) (lf 918844280247222336) (lf 1990819) (lf 1990819)) (node (lf 141303956185273) (lf 9002902895471056437256) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 100616656707719) (lf 900819991971561526) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535120437257) (lf 6715398563727063498796) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905372803301) (lf 1117010363385905238) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178761) (lf 1153030366324899862) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630585349) (lf 3490135) (lf 972885277557784644) (lf 4630585349)) (node (lf 8781505959233624260750) (lf 131948912312387) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14161584277) (lf 900815587818078254) (lf 14161584277) (lf 14161584277)) (node (lf 62129856946257) (lf 137998776270870) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1155205) (lf 3473791) (lf 1155205) (lf 1155205)) (node (lf 7010591510958326464662) (lf 900819985864507422) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056403) (lf 9150548929844295155764) (lf 2056403) (lf 2056403)) (node (lf 69826975031351) (lf 1130534362850115672) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 253979) (lf 94568939257900) (lf 253979) (lf 253979)) (node (lf 565315) (lf 9371729708147047514152) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 1135024762163740736) (lf 15638241445) (lf 15638241445)) (node (lf 14020088513050675216444) (lf 9002749775282748817420) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 57727112241161) (lf 112161125400640) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502109321) (lf 8855247897879028072492) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449976939) (lf 9372063014101892137072) (lf 7449976939) (lf 7449976939)) (node (lf 3359007) (lf 1153012775078117412) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221798021) (lf 3162467) (lf 8560262136579375169606) (lf 13221798021)) (node (lf 7717953587) (lf 1144050653250650179) (lf 7717953587) (lf 7717953587)) (node (lf 103367511432038939215151174) (lf 8855355985369596788782) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507124990184) (lf 140754334023716) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 11745222795) (lf 107214597963806) (lf 11745222795) (lf 11745222795)) (node (lf 499763) (lf 918844280247222302) (lf 499763) (lf 499763)) (node (lf 53332690018385) (lf 100062001102902) (lf 53332690018385) (lf 53332690018385)) (node (lf 140204310192311) (lf 1130538762775740532) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1466531) (lf 1144021519279570988) (lf 1466531) (lf 1466531)) (node (lf 15369609413) (lf 918826688061112360) (lf 15369609413) (lf 15369609413)) (node (lf 7986798663) (lf 9298077857433082495048) (lf 7986798663) (lf 7986798663)) (node (lf 115457101795695841518534718) (lf 1062927584633421838) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1044936279962468516) (lf 139648916504640) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1679437) (lf 1116987273641459756) (lf 1679437) (lf 1679437)) (node (lf 110016382146554406048989228) (lf 1130534357481406472) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3178801) (lf 8707908128071660404772) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10134610055) (lf 3309935) (lf 140753461166160) (lf 10134610055)) (node (lf 103916265447589) (lf 819749693805658142) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061571222) (lf 9298276001523035996206) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13724936103172250681396) (lf 138004280049768) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 12013723795) (lf 131948912074782) (lf 12013723795) (lf 12013723795)) (node (lf 2056371) (lf 1135024762163740702) (lf 2056371) (lf 2056371)) (node (lf 876579) (lf 9298077847537477845046) (lf 876579) (lf 876579)) (node (lf 141303956300021) (lf 1153012773199069192) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 125906229436549) (lf 1080959579020197934) (lf 125906229436549) (lf 125906229436549)) (node (lf 15503777927) (lf 9298077839840896450600) (lf 15503777927) (lf 15503777927)) (node (lf 66527500738633) (lf 9372081006510169096264) (lf 66527500738633) (lf 66527500738633)) (node (lf 141304291885296) (lf 9076861015148939018260) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 3020201997) (lf 1135017065582231619) (lf 3020201997) (lf 3020201997)) (node (lf 129756131000460) (lf 963864884700430380) (lf 129756131000460) (lf 129756131000460)) (node (lf 130307497500845) (lf 1130537656284774412) (lf 130307497500845) (lf 130307497500845)) (node (lf 3408193) (lf 1153049059096592422) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335431) (lf 3457357) (lf 1062977067757174888) (lf 1335431)) (node (lf 7449468943) (lf 117658683703382) (lf 7449468943) (lf 7449468943)) (node (lf 12396716473473078755400) (lf 8855247898978539700270) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 140203907735727) (lf 1130511268542185492) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11476787339) (lf 3219847) (lf 11476787339) (lf 11476787339)) (node (lf 11437512784544503480342) (lf 1144009971319816222) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 761939) (lf 8855337974269622157364) (lf 761939) (lf 761939)) (node (lf 2023543) (lf 1130537660177088582) (lf 2023543) (lf 2023543))) (node (node (lf 117657878806662) (lf 92369916264488) (lf 117657878806662) (lf 117657878806662)) (node (lf 8523358271) (lf 8855211866882985787432) (lf 8523358271) (lf 8523358271)) (node (lf 7852597349) (lf 1117002666804314176) (lf 7852597349) (lf 7852597349)) (node (lf 9445854497302812360888) (lf 1062924286098538504) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 127005338427527) (lf 963877534855512118) (lf 127005338427527) (lf 127005338427527)) (node (lf 57730333810761) (lf 7895990184446622285868) (lf 57730333810761) (lf 57730333810761)) (node (lf 136904835899561) (lf 9298239994716249522262) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326217) (lf 140747555340310) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483200005) (lf 3391835) (lf 1098986069003206724) (lf 2483200005)) (node (lf 4362461225) (lf 136352529055840) (lf 4362461225) (lf 4362461225)) (node (lf 16443449493) (lf 1080959575597252654) (lf 16443449493) (lf 16443449493)) (node (lf 7584211025) (lf 140754333909014) (lf 7584211025) (lf 7584211025))) (node (node (lf 1679501) (lf 92369915805726) (lf 1679501) (lf 1679501)) (node (lf 9076653869361651826838) (lf 1080963973643681822) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389402717) (lf 1116991671688233012) (lf 8389402717) (lf 8389402717)) (node (lf 136905775538359) (lf 1130533264412213352) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 12617678988) (lf 918828887084392492) (lf 12617678988) (lf 12617678988)) (node (lf 1614019) (lf 9297969753449839362088) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 138546787385408) (lf 16443547845) (lf 16443547845)) (node (lf 141304224653501) (lf 140749837533196) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 7046766601) (lf 117653516083264) (lf 7046766601) (lf 7046766601)) (node (lf 972888033719779464) (lf 819749694476828716) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040943819) (lf 1130480481410842632) (lf 16040943819) (lf 16040943819)) (node (lf 3522847) (lf 140749837729828) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617319431) (lf 3178857) (lf 1044953867785797712) (lf 2617319431)) (node (lf 12282388627) (lf 774711497837576222) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748167) (lf 963865984212058158) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986913395) (lf 137999850012710) (lf 7986913395) (lf 7986913395))) (node (node (lf 1433743) (lf 109962102112286) (lf 1433743) (lf 1433743)) (node (lf 516123) (lf 1117002666804314142) (lf 516123) (lf 516123)) (node (lf 1585320401457348688) (lf 1144014369366474806) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9372063017957968232630) (lf 666607517010395144) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 55528894341157) (lf 95662008434734) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736550504451858498) (lf 1144006672785080360) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16577798375) (lf 9150548940839411433544) (lf 16577798375) (lf 16577798375)) (node (lf 9445881521099734106334) (lf 9076861011850404134926) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1044936279962452104) (lf 918844286085726280) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 59928820162573) (lf 7896107278036934131756) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057873069) (lf 1130481581190922252) (lf 132507057873069) (lf 132507057873069)) (node (lf 3424565) (lf 101166210482214) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355901063) (lf 3178869) (lf 9076861061328427384936) (lf 13355901063)) (node (lf 134702591025317) (lf 963864884028997662) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777753) (lf 7527091336166825705524) (lf 1777753) (lf 1777753)) (node (lf 16712114419) (lf 138005219573878) (lf 16712114419) (lf 16712114419))) (node (node (lf 3556941843) (lf 136352529055774) (lf 3556941843) (lf 3556941843)) (node (lf 4362575925) (lf 138546787385374) (lf 4362575925) (lf 4362575925)) (node (lf 1925349) (lf 9150548930943806783542) (lf 1925349) (lf 1925349)) (node (lf 141303956299993) (lf 972878683709308936) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 8412526037914533249156) (lf 98966985769012) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120453701) (lf 9150548923247225389096) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500509225) (lf 9298122895628379537484) (lf 66527500509225) (lf 66527500509225)) (node (lf 3187075) (lf 1153011674626949142) (lf 3187075) (lf 3187075))) (node (node (lf 95119232770189) (lf 963882476215304259) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845511) (lf 9371909854331165917228) (lf 16040845511) (lf 16040845511)) (node (lf 8855504637150434525356) (lf 1130493675953225742) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3547567) (lf 972885284000301124) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548869) (lf 3293509) (lf 972886383511928902) (lf 548869)) (node (lf 130303739076749) (lf 1080976071694614604) (lf 130303739076749) (lf 130303739076749)) (node (lf 130855441318030) (lf 9150666019036560490540) (lf 130855441318030) (lf 130855441318030)) (node (lf 69826572574767) (lf 137998239399950) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9740205152082650513412) (lf 3211639) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 9002857885867424759972) (lf 1144008871808172062) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120901719) (lf 9297978767246163886132) (lf 8120901719) (lf 8120901719)) (node (lf 139104933028069) (lf 1130531062973005892) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1220741) (lf 139646432993310) (lf 1220741) (lf 1220741)) (node (lf 8389107757) (lf 1135043453861691422) (lf 8389107757) (lf 8389107757)) (node (lf 1990887) (lf 1135007169977778230) (lf 1990887) (lf 1990887)) (node (lf 141303956283625) (lf 7969876220142187741192) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 88859811120685952419553314) (lf 963869282075697204) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729796874311) (lf 1144006672785342504) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807751488355205487591464) (lf 1144026463994642508) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3326211) (lf 1062950677196406806) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335443) (lf 3293521) (lf 140753864425588) (lf 1335443)) (node (lf 131404458746023) (lf 1080981571400237142) (lf 131404458746023) (lf 131404458746023)) (node (lf 1728659) (lf 7379517380278345973806) (lf 1728659) (lf 1728659)) (node (lf 17114718439) (lf 1130534358286712852) (lf 17114718439) (lf 17114718439))) (node (node (lf 9887797121270128132100) (lf 3473789) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 135802102669479) (lf 963869282075574302) (lf 135802102669479) (lf 135802102669479)) (node (lf 778267) (lf 918833286473154612) (lf 778267) (lf 778267)) (node (lf 69827109511255) (lf 138004547862608) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 5972877333) (lf 1116999921246863400) (lf 5972877333) (lf 5972877333)) (node (lf 8523341871) (lf 7379481348182792060968) (lf 8523341871) (lf 8523341871)) (node (lf 7315693605) (lf 1080976068271767616) (lf 7315693605) (lf 7315693605)) (node (lf 2089211) (lf 1153040260990173192) (lf 2089211) (lf 2089211))) (node (node (lf 8486322024707295297670) (lf 1116992771199623222) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502125765) (lf 9371729710346070769708) (lf 119310502125765) (lf 119310502125765)) (node (lf 136904835670185) (lf 1117024657037197408) (lf 136904835670185) (lf 136904835670185)) (node (lf 3211535) (lf 9076861016248450646038) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074084997) (lf 3375457) (lf 9076861041537218084932) (lf 11074084997)) (node (lf 7583834157) (lf 139646433230915) (lf 7583834157) (lf 7583834157)) (node (lf 134154513055892) (lf 7896107279136445759534) (lf 134154513055892) (lf 134154513055892)) (node (lf 13577312605488510992464) (lf 137999715794980) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13758734477) (lf 95662008287262) (lf 13758734477) (lf 13758734477)) (node (lf 136901614280873) (lf 112155286831134) (lf 136901614280873) (lf 136901614280873)) (node (lf 6510338079) (lf 9372026952319524274228) (lf 6510338079) (lf 6510338079)) (node (lf 136905775440055) (lf 1130534364192292972) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 86441664369572064459407374) (lf 94564442988588) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11953940561512800755778) (lf 7896026211044618059816) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7449944167) (lf 1135043453861691456) (lf 7449944167) (lf 7449944167)) (node (lf 1153060609606910140) (lf 738668409583337486) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 128105521160359) (lf 131954482479168) (lf 128105521160359) (lf 128105521160359)) (node (lf 7181279307) (lf 9150404810258172526636) (lf 7181279307) (lf 7181279307)) (node (lf 68726792478797) (lf 138001058430984) (lf 68726792478797) (lf 68726792478797)) (node (lf 3309861) (lf 1062939679261327396) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617434119) (lf 3195245) (lf 1062977062656868432) (lf 2617434119)) (node (lf 64324987297813) (lf 92365419511838) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441649815) (lf 1080959575597514798) (lf 119311441649815) (lf 119311441649815)) (node (lf 9224480056519836713138) (lf 1130537658029604902) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1171593) (lf 112163272884254) (lf 1171593) (lf 1171593)) (node (lf 1548467) (lf 1080976068271767582) (lf 1548467) (lf 1548467)) (node (lf 942181) (lf 9150485880549023481910) (lf 942181) (lf 942181)) (node (lf 66528440393833) (lf 738665111048454152) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 95119098552453) (lf 918829992434565166) (lf 95119098552453) (lf 95119098552453)) (node (lf 14430052551) (lf 9150485872852442087464) (lf 14430052551) (lf 14430052551)) (node (lf 16040911015) (lf 1135017065582428232) (lf 16040911015) (lf 16040911015)) (node (lf 141304359002361) (lf 1044936278552674324) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 11611234443) (lf 109962102308936) (lf 11611234443) (lf 11611234443)) (node (lf 130305886871749) (lf 9371846803936382615596) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057823949) (lf 1130511268005314572) (lf 132507057823949) (lf 132507057823949)) (node (lf 3359035) (lf 972868784883367974) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 127555697705040) (lf 77978150488493595035746308)) (node (lf 1062952877763674252) (lf 1117004870861127756) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750395977) (lf 9372080991117006307372) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735787) (lf 1130534357884059662) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 13490266249) (lf 3309943) (lf 13490266249) (lf 13490266249)) (node (lf 9002857885867424645268) (lf 900815587817930782) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12691900407449987498056) (lf 963869282075672628) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 136905641205941) (lf 1130538759554515012) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3691241495) (lf 92369916002344) (lf 3691241495) (lf 3691241495)) (node (lf 1548461) (lf 6641602578033813061672) (lf 1548461) (lf 1548461)) (node (lf 1925315) (lf 9298276005921082507318) (lf 1925315) (lf 1925315)) (node (lf 136905641238713) (lf 891787498379329544) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 100617059377319) (lf 1116991671687995444) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259986953) (lf 9372062974519473537064) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789404841) (lf 9372062994310682837068) (lf 132506789404841) (lf 132506789404841)) (node (lf 3482023) (lf 8781532967083465801750) (lf 3482023) (lf 3482023)))) (node (node (node (lf 872488965) (lf 3359063) (lf 8560181070686570725444) (lf 872488965)) (node (lf 1071952929991475342) (lf 1135024762163740739) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16443449555) (lf 9150404811357684154414) (lf 16443449555) (lf 16443449555)) (node (lf 9372026984762366017710) (lf 138001058545686) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 13758472331) (lf 3383707) (lf 13758472331) (lf 13758472331)) (node (lf 135801968418967) (lf 1135006070465789982) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827019) (lf 9371864822732938641460) (lf 1827019) (lf 1827019)) (node (lf 69826975260727) (lf 17181925456) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 153937533648916) (lf 783720904101576748) (lf 153937533648916) (lf 153937533648916)) (node (lf 17114325167) (lf 8855220874082240544808) (lf 17114325167) (lf 17114325167)) (node (lf 15906709733) (lf 117654187327552) (lf 15906709733) (lf 15906709733)) (node (lf 68727329366109) (lf 7969669056758351577100) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 57727112241189) (lf 109955995164736) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502125705) (lf 7527082324569524437036) (lf 119310502125705) (lf 119310502125705)) (node (lf 9150634525732254580904) (lf 1144050653250650208) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3424537) (lf 828753601907441700) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 1098987168514834502) (lf 13221601413)) (node (lf 1369155863667114024) (lf 1144046259834699888) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 48934106488855) (lf 9371846805035894243374) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303419347177) (lf 1130534359360454692) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9961448981879698046982) (lf 98960543219742) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 136351858475176) (lf 136347495432222) (lf 136351858475176) (lf 136351858475176)) (node (lf 1827031) (lf 900819985864589366) (lf 1827031) (lf 1827031)) (node (lf 135805995245751) (lf 1130537662861443182) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1351843) (lf 1116987276527599660) (lf 1351843) (lf 1351843)) (node (lf 11953940561512599404548) (lf 9297978760649094119464) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7986864231) (lf 918844281589432392) (lf 7986864231) (lf 7986864231)) (node (lf 14093884496544902529086) (lf 140749837549582) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 128104447385737) (lf 138549404860480) (lf 128104447385737) (lf 128104447385737)) (node (lf 1925323) (lf 963864884029161516) (lf 1925323) (lf 1925323)) (node (lf 62129722466349) (lf 1130522262853320712) (lf 62129722466349) (lf 62129722466349)) (node (lf 3227943) (lf 140748494864420) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10134560903) (lf 3211631) (lf 1108015258624950352) (lf 10134560903)) (node (lf 11363716799950764670996) (lf 1144006672784883742) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 135804116066455) (lf 9150666020136072118318) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727597867061) (lf 138001998348358) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5570224147) (lf 6442999838) (lf 5570224147) (lf 5570224147)) (node (lf 1564843) (lf 117654187327518) (lf 1564843) (lf 1564843)) (node (lf 942183) (lf 918834385984782390) (lf 942183) (lf 942183)) (node (lf 1693419988264583256) (lf 747672310303211528) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 99517413499013) (lf 95668451147822) (lf 99517413499013) (lf 99517413499013)) (node (lf 118210990497927) (lf 918826689403387944) (lf 118210990497927) (lf 118210990497927)) (node (lf 9076870068535266164902) (lf 9372026963314640552008) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 1157564759124410608) (lf 972858889278717972) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 8633859947400709554314) (lf 1117002669690388552) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 112713499443340) (lf 9150503889449974857772) (lf 112713499443340) (lf 112713499443340)) (node (lf 132507057627309) (lf 1130531059214909452) (lf 132507057627309) (lf 132507057627309)) (node (lf 3522875) (lf 8560262118987189125158) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597573) (lf 3539273) (lf 1062968271664152664) (lf 1597573)) (node (lf 3154468879) (lf 1144026466477916236) (lf 3154468879) (lf 3154468879)) (node (lf 1513271052884082760) (lf 7527082325669036064814) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 16175194343) (lf 1130493676355878932) (lf 16175194343) (lf 16175194343))) (node (node (lf 9597722763) (lf 3449251) (lf 9597722763) (lf 9597722763)) (node (lf 11437512784544503578662) (lf 1080959575597105182) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711885001) (lf 1135006070465888308) (lf 16711885001) (lf 16711885001)) (node (lf 16980549813) (lf 1130531063107223622) (lf 16980549813) (lf 16980549813))) (node (node (lf 118209782145171) (lf 918826688060915747) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592311) (lf 7527046293573482151976) (lf 4362592311) (lf 4362592311)) (node (lf 8929278100447367282850) (lf 963880277192015936) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141303956054201) (lf 1153030365385375752) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 127005875314855) (lf 900827140072210486) (lf 127005875314855) (lf 127005875314855)) (node (lf 57730333745221) (lf 783720897457799212) (lf 57730333745221) (lf 57730333745221)) (node (lf 132506789388489) (lf 1135024762163822678) (lf 132506789388489) (lf 132506789388489)) (node (lf 3211529) (lf 972859988790345750) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409392645) (lf 3539287) (lf 1044942872669454404) (lf 1409392645)) (node (lf 3154485289) (lf 131954482479200) (lf 3154485289) (lf 3154485289)) (node (lf 16443400341) (lf 918829986595995694) (lf 16443400341) (lf 16443400341)) (node (lf 7584211053) (lf 1130531059885998102) (lf 7584211053) (lf 7584211053))) (node (node (lf 11610988677) (lf 3506559) (lf 11610988677) (lf 11610988677)) (node (lf 9076653869361651925158) (lf 918834384642424862) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056395) (lf 9298122882434240004148) (lf 2056395) (lf 2056395)) (node (lf 113038991888536552793096246) (lf 1130537661385048152) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1220749) (lf 900814494413422636) (lf 1220749) (lf 1220749)) (node (lf 581699) (lf 7379508369780556333096) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 1144031961552699456) (lf 16443613413) (lf 16443613413)) (node (lf 14020088513050138345532) (lf 882806691430170636) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 2751766537) (lf 112155286855744) (lf 2751766537) (lf 2751766537)) (node (lf 128106595131529) (lf 9150395803058917769260) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 9372081028500401651824) (lf 16040960235) (lf 16040960235)) (node (lf 3408159) (lf 101166076264484) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1105927) (lf 3195235) (lf 8707836089169320017990) (lf 1105927)) (node (lf 12282405043) (lf 1144050657881211000) (lf 12282405043) (lf 12282405043)) (node (lf 103366625961301253300994070) (lf 9150503890549486485550) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140753663541484) (lf 138001058676774) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1171595) (lf 10939269150) (lf 1171595) (lf 1171595)) (node (lf 499739) (lf 963880277192015902) (lf 499739) (lf 499739)) (node (lf 12986944728738600517712) (lf 1080963973643763766) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 135805189939383) (lf 140754334679156) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1351717) (lf 810743593928343587) (lf 1351717) (lf 1351717)) (node (lf 13758931077) (lf 963862685005905960) (lf 13758931077) (lf 13758931077)) (node (lf 7986798631) (lf 9371864833728054919240) (lf 7986798631) (lf 7986798631)) (node (lf 141304358953199) (lf 1071934784022380558) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1044928033423917192) (lf 139646432993344) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59928820162635) (lf 1135001672419377196) (lf 59928820162635) (lf 59928820162635)) (node (lf 110016824868412175078228012) (lf 1130537656016338952) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3211569) (lf 1153049058962374692) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11208351879) (lf 3342703) (lf 140753998102608) (lf 11208351879)) (node (lf 103916265447573) (lf 94562295316510) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076770979996205891734) (lf 9372062977818008420398) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13724918087124272316468) (lf 138004548485228) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 14161207443) (lf 131954482479134) (lf 14161207443) (lf 14161207443)) (node (lf 2056363) (lf 1144031961552699422) (lf 2056363) (lf 2056363)) (node (lf 942115) (lf 9371864823832450269238) (lf 942115) (lf 942115)) (node (lf 136905775554793) (lf 882806691161735176) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 6641602578041397330052) (lf 1116988376039227438) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023044231) (lf 9371864816135868874792) (lf 127008023044231) (lf 127008023044231)) (node (lf 57731139051561) (lf 963882476886474828) (lf 57731139051561) (lf 57731139051561)) (node (lf 141304291852528) (lf 828752501456273430) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 7315234853) (lf 1144024267454660680) (lf 7315234853) (lf 7315234853)) (node (lf 16040681671) (lf 8855401020266358947884) (lf 16040681671) (lf 16040681671)) (node (lf 139104127393965) (lf 1130538755796418572) (lf 139104127393965) (lf 139104127393965)) (node (lf 3440961) (lf 9076861025044543668262) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597575) (lf 3490125) (lf 140753059119208) (lf 1597575)) (node (lf 25841409253391) (lf 117654187327555) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728595) (lf 9150395804158429397038) (lf 1728595) (lf 1728595)) (node (lf 16175194287) (lf 1130512368053829652) (lf 16175194287) (lf 16175194287))) (node (node (lf 909820592747806859) (lf 3375485) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 93696104730988573316399126) (lf 819754091852234782) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1007709) (lf 9150485879449511854132) (lf 1007709) (lf 1007709)) (node (lf 69827109511283) (lf 1130538759688732742) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 117659959222418) (lf 107213658783784) (lf 117659959222418) (lf 117659959222418)) (node (lf 4228309039) (lf 9371720700947792756776) (lf 4228309039) (lf 4228309039)) (node (lf 7047258181) (lf 1135017065582231616) (lf 7047258181) (lf 7047258181)) (node (lf 9187586568371679461560) (lf 1098953083654373384) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 6715398561535624495238) (lf 100066497658934) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 48933703852041) (lf 783720899605282860) (lf 48933703852041) (lf 48933703852041)) (node (lf 128108474212521) (lf 9372026971011221946454) (lf 128108474212521) (lf 128108474212521)) (node (lf 3178765) (lf 8707836062781040951318) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630683653) (lf 3473755) (lf 1107993268392165444) (lf 4630683653)) (node (lf 7583686697) (lf 138549404860512) (lf 7583686697) (lf 7583686697)) (node (lf 16443285653) (lf 1116988373153087534) (lf 16443285653) (lf 16443285653)) (node (lf 62129722695761) (lf 1130494776941264932) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13758734477) (lf 107213658325022) (lf 13758734477) (lf 13758734477)) (node (lf 9076653868811560468630) (lf 1116992771199516702) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369933) (lf 1135006070466150452) (lf 8389369933) (lf 8389369933)) (node (lf 140204444672231) (lf 1130534363923857512) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10551816850382935736334) (lf 918841537910636588) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1630403) (lf 9371756729744811786280) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 139646433230912) (lf 16443547813) (lf 16443547813)) (node (lf 139104664527037) (lf 1062926485121794060) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 101716168335525) (lf 10939531328) (lf 101716168335525) (lf 101716168335525)) (node (lf 1044945627757707400) (lf 7527091331768779194412) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943787) (lf 1130481580922486792) (lf 16040943787) (lf 16040943787)) (node (lf 3178789) (lf 882795692287361060) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764803079) (lf 3211625) (lf 1062968266563715152) (lf 4764803079)) (node (lf 16308953267) (lf 783718697226534942) (lf 16308953267) (lf 16308953267)) (node (lf 119311441748119) (lf 8855401021365870575662) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986896979) (lf 1130522264866586662) (lf 7986896979) (lf 7986896979))) (node (node (lf 11745222795) (lf 109955995164702) (lf 11745222795) (lf 11745222795)) (node (lf 1007679) (lf 1135017065582231582) (lf 1007679) (lf 1007679)) (node (lf 1585320401457315920) (lf 7527172402059630149686) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9150697582724241866934) (lf 828744803935240200) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 88255274378863047984037892) (lf 107214061174830) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027664485213765386246) (lf 7527172394363048755240) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638257863) (lf 9298122893429356281928) (lf 15638257863) (lf 15638257863)) (node (lf 9445881521099734106302) (lf 675621313334919188) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1400875) (lf 918844288233209928) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 900814489917128748) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639757) (lf 1130484879725854732) (lf 139104127639757) (lf 139104127639757)) (node (lf 3522869) (lf 972878685722574886) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13356032135) (lf 3195253) (lf 1153051262549065832) (lf 13356032135)) (node (lf 134702591025301) (lf 94564442800158) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287348809) (lf 7896026217641687826484) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905641320629) (lf 17181925560) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12147925139) (lf 138549404860446) (lf 12147925139) (lf 12147925139)) (node (lf 4362575917) (lf 139646433230878) (lf 4362575917) (lf 4362575917)) (node (lf 1990885) (lf 9298122883533751631926) (lf 1990885) (lf 1990885)) (node (lf 141303956299961) (lf 1044936277747367944) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 8412526040113556504708) (lf 900818892459933748) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964805) (lf 9298122875837170237480) (lf 48933166964805) (lf 48933166964805)) (node (lf 108807751488355205487820872) (lf 9371909871923351961676) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3195139) (lf 882806692101259286) (lf 3195139) (lf 3195139))) (node (node (lf 130303739125925) (lf 963882483530252364) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040648847) (lf 1080958476085887020) (lf 16040648847) (lf 16040648847)) (node (lf 9298240007368015970476) (lf 1130494775464869902) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3178821) (lf 1044942878038360132) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p43684 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x485602f9227242a021a913c0350062489a914c087024a00d4913cf61244b10ec7df52238062455a910c64d1f9d487e10c8188a43b0cdc0a6855903160d8c148844b0dbd484e7e1920d1f82484c7d8921b00be48548ef8086a4373f042ac814d1f86017c7e6920b102621143e8818b05220a4c0958f79243343a47b052178552483290ac79d0fe220548b952139f861584908cfb7241f445c906c1291ef1482e19b8555089a0d8a904d1c70311481e211847aa40b049c7b0520388ca12628e3d1c70fa5480621c8fcaa3ff1b942348498a3fb04ac7b051fb82260d8a8fcc34d219e20328e5c89d239547de3f88814a3eb21143e851f38e2e3f3a8f8c14d031647240c482911f9a084c8f7c5630eae46048f6c50d0c5d47ae01a834aa3d3146c2c2445f88c6117c25c51e7a3c616128f2d17123c7450c42e51e180f63ec403e8fc10ab201d47a38001000a001c10c81890fa61fc440a83630896113408f82a91f99477e0188f6101e23edc154811aa3bb13d427691db843606228ecc3350a520d328ebc79d23ab1fc440a917088f31d5c7e7447788ee12b423c51d3884611d28e8c0dd1e8d473e330853d0a2d473619a889d006a472e400834ca3930a4c8d351c78fe221942c051c586f60e9c2c2851f1f7d470e019802f1e6547062aa845306c546fe422879aa37b01bc04842bd8ad201cc1bc42bb85760bb415e51bb8a621c342d751b98a621c3c2d751b780c2025400751b580e615942308378a34f05348d351b3808e01cc04851b18f9e46be44587a8a35b119c1bc51ab8026004408d51a9802204728d3c54d00ce062a147c6610df21b7a145c28f05ce0a2a8d2c1350e4613141948751211a050a8d1c4cf06ce11c2866c07f21994686269861b0eb9436e19790daa33f048c64b83071755048e18082fd05fe2ee208fc1230036047a8cec6c32221466e0a7804d02ed180e1e484048bff180c27e85fea333152c2c251978a8205fa21ac4350971465633091938a7a1a6a8c8c32b0569463e078811ca31b13ec27e862ea3171fc443241fb8a7243020afc14b007207ec0af518982120a22370c7270e4a1dca36ec6dd0a0e1b828c3c56b034d1fbe45c82e30ffa1fba8c2c299230722cc3f2c8970fc946062b187570db545fe36d86d9056611ca8bec4250ccd45ee44e887ea2f3054c0f3802aa2ef1d5c317515780be455a8bac01d0a2d45ce2ac9171866e0d828b7c33700d60d8a3e2c7c5110321cc440516d84ae0be28b5c1510ace145a8b4c8550f29454e1c49152a2cf07142b3807103451f0604387c122cb22743cb516390c21f6644587d8a2c3160c8afc18922bb215442e4827908a209a8adc89b0fa9454e8a79153010d45668a18820a2af0cdc1b09155810e202c8a9c89b0f2945461d083871b95198e28b87290cc612e28a7c337029a1f2c405818b0d560d8a450c55b0b551e2e450878b1092136a44ac8a50dde1e363c68894a29b0c04399514b897a1cc28a4c3350695451e19b835ca28b1efc8a1c89b101545060a5815e8e671c8439947318e421cc289fc721060a1cca89ec3350a3e0e4c1a5510d90d21f0a3adc75b221944ee28f83970b0944e634b8744a26f0d441f751358e4e134436a8760a26704d4190810f028544c634986810a2d44be39186a70e9944b618385d30e6d44ae42788510ff144a639286890e91449e22c912590661ee23a3c7250e8a1d1c33085370a2d448e0a780470a7e09f40e5817c8f031e043bf51218e4e1ae43b084ad0ccd447e26e8753223b22b4423511b8266212c3d7c8970f5d44661978764a22f054415281c70349445631d85470b0d444e290815ea2230cb43af510f88ca0de2886c4330971442e35b84e70b09442612f82f8a20f1a4438f510584ae0ada881c89b10b9440607881208ecb1c9c3b24883867a053c02a802a90db226c43647858f0a220a87fce0f097143f687b885ea1f7150402a8358a1f3211440350f7913a1f023e4c0f305f11e263c487c8a1eb43141a6483990e620e2864c4b905d604f23dad0c90f6943ce39d8778a1e30f241f750e7a1ce1ed2877c60504611e4e3da8793108e1372876c56b034943ae0a881a6a1d303c408d50e7915e211a872c10721c7040401550e18a1a1a6a86fc1e50461437686584dca1b71c9c269862d0ec543660a8856d034d435e3b38d3ca1ab108c22350d3900621a644587a28fbf222c43447918f221f7a868c7250e8d433e44e8800a19b15b40d2482f915e20ba865d09310914326457889e906b214441a48338f1a20ca863c807108a1f1a3afc7270ebd4316400889d10bd430e33783050e6943062db85faa17f1f7444b88a4a17b079411650bb8aba16a22d9c1e50bea05a410545b18b6213ec2d948798ac61b6a3c7c78f10f142e6456889ea16f0afc85ac2f3046942ce0a9815505f142c60f2820ea15f1f2c44d87fea15b1c9418885f70e9142ae84e8332a15305941848208a14f1fd43edc8a30fb542961a083430971428e12b90a183ca0c2417c509f81f604ba84ed0930fe9309e18c8317184d426e1298298a1331efc42ac89b0f951fee3c887fa8efb1df442a84f8a12f03c4015509588461112849c8a3114142463f9908f915e1ed2846c8b70f7721443dd48ad915e22b2845c3090415422645688af0fe5138609a84c70636050a26fc4e10936137a843c3cf0805) (q (ReplayFast.packedGroup 6 0x489c93c8fc11f62015c0d880870ab20cdc3ce879b0fe2211440a87d106c6044c915527b8cc21b6293ccee700f63de4907807b1ef23edc0e38fc100ae489c38c81251ec20b3c19b82a71f9a470492cc80d113a200490ac4eb242947de27191708f47049c7bc41a7834e3b9c7e291f724b21e8a93bc151219949d60a680e901ce3ccc7a380950432018c0c69273a362034290dc6c905751e8e2af83b11f6e074492f85b10b5e3efc31885190a5e0cd47e38091005a010c79983df069a201c4018845111621ac3d181f90baa029c2da809524a547de7e2925923ed47e63648476a3ef3f040d38ee71f8a3edc0e891f91ef215547d8921b077247dc7e1521ba3f23de42aa8fb103a202442ac806b029a46ac07382911e8e086490d51f983a20cdc03491f907720edc7e18fbf089e03a4799803b01ce3d1c04a92751f621564937821906c60434939880ea4eb01a419b81510ac206940d182a704263f348d791c0a3f301a40e88337012200540168049008a010c7df8f611e6603b40738f4724de3ec42b081a50b5e0a9c28c8fcd23f247028fbc06b01ce3d1c10c82cf0ab2053414882a9031a3f343e991f7241549ce44587a9019d49c60fc8fc6a4df1564035814d066e025410c91b70f0e1e0c3bf87f1108a227440a87d10f4e0d8c0c68115019d49b619b87cd113a200490a843b00763efa8d7c0d1235e203a935c4b3095e11c2934c0e71e8d485e400889d00d6485a8add15b0f9548869108fc8a4cf15840e4925d876e4972920c55f038e497c7df852524823f1a932c4b308e148ce19e804f2465498640992610d6d13ae21d843d09d63efa13bc27705a1495623492498552047a923c2a9059d49161e48408a47f16d42ea523b88961b728d6c55f067e0eb48d65237866e0a4c8e0922b23eb47d4409523387d60d6290ec4cf0971477e19a834ca21f0cfc2ae83ad221d0ac62a89170834f3f140d392590562477c924521b831a47568ea87d2a3bf0ac40d485190ac216ac2d78fb7222e3de48ef8fbf0a4a48cc7e351df8766483a158d259056113ae2948fca89d31ae428b435f80be482a158c51909d6138c274835f23be3f0c15884e906be157c92342b19f62017492a42ad855a0ac417c51df8abe0eb4922435f89c63f048ef85610aba3ec41af921aa3bf3f0427491df243a486c9238fb0a3bf3f0490e8fc300be48dc043812923be3de291bc4e323ad4876271835e89d313ac2718fc70a4614947e58fbf09d2497c21c8fc3246e017490e8fb0a46f48ec3cd88450fa2487491b8fb0a43b071c7db44e99f8e14947df85231f963f0427485610aba3ec421c921a89d3017c7e385251f7e148c7e584391f86484c3ce87f1102a482c7e6866109d1484e043812b2386477609b8f6089d313a4271879d0f361fc442288150fa20d8c90e844b089e484c7d841a79f8a069c92c91dd247e15849245263913a215c27c5261908a223a91fc52f035248fa92dc1510349477692c91dc8f0b1e144035211913622128eed24923ba496c908525f8abe0ea492ec5330b5d496e8ee855f067e3f1c0d483ad06f216bc2d891bb08ce119428185331f963de47e68fbf0cba016c19a925b0346492292dc6310426187c7e491d18b6a153c306886f10ee22743f888570f5613e4006c00d01a2474292cd2311f6d495e00180d0a3bb3f040d48fb723ba49260d88fb0a42f20348b951dd80be0cdc0a88561222e06947bc82a71f9a4704406889d10024774907c1291f85477619b9227024a48547b041a79f8a069c90b92491f8647747db87031f9a495c2af920ea3bb49247e1855f23ba3f347db924124af3ec40a6805d0aae495691d879b108a1f4491b52539f920ffc7a352418a5e4902928c5b70bf947769248fc30abe14bc9288fb100ba48ec3cb879d0f3622743f88845100221dc3e892391f7e0ea42d486310c923f242a991dd04361832928c55f02a23edc0e3924f854e0692924c55f075a49342979244a42f492490b8fb0a49b1c647db52179f823edc9218031244e3d847e1921b242e04a48748f78a497112c1488120a4933f142b092491f6e1c6488b920d1f8549267e28561034e491e29792411f6d491691985a8a48715648ab5241838e48fe91985aaa47b11a488052338c9e3f3a909c6df05663de20d3cfc51f8e069c9098fc324663ec402e923b0f3621143e88797113a200491e805d029a157c19f8379247e3f342ab9237831248dc10d8fc8a47f11bc906523d87523efc91cc335247148ee2af833f1c8e021c094802d006a470c7bc8fbf075214cc1ac837908460fa423684b8a47300d41a6523787fe48d610c8f46a4673f1c90992119f86157c90852318e2a3f3a917c1ed05f145968b28800a45b00d48ec52138abe0cfc1d6837908ce11947bc8fcd00b648a43ce879b0fe2211443b87d124263ec40a685570526062a909c55f067e0eb41bc84651f9a484c7db8719038e2d9a909c1510dca3edc0e381a30b62084c318861f1f9216d42a7860c834f3f1c7e28fc12426069c7e2522b829a15640c545558ac2445a23cc4791f91069e91381a71f9a15548ab521588760d347df41a7a42a3ec402f9227010e1e743f88877102a1c040d382a71f6d0d7e9139156834f15840a88337034e084c7e7922b0aa23f243ab86dd08960d7a915c33706c6112c36e874b0eae3f242da86370c15) (ReplayFast.packedGroup 6 0x160a006cfc51f6e48c40d3837b1f6e003477380d300e63f140e892811ec2497c7df83350abe49e49308090801b00340d88fc501a6157c19f81a706f6391c1118f7900fa0de48d684cf08d63f0c1cc8fbf0a66445a111c223001a0a4c7e6920f04460a44006805d029a3f14069855f034e0dec887846500f21b7c36e8f4709fe16a430d87a91f9208642a981888447034c0d38fc5044614cc7df83991f860ff47bc885780fa46b21fec1a71f8a088c2998fbf07323f0c19a852f1f8e14c47e58519001a01740a680d31c8e477403c8f47043206143e6889d10ae04947b092031f9a155c32e84f90b6a3f241fe843187ee10c425c520381a63f1411185331f7e069c1cc8fc306f6480a8eec1a71f8a088c2998fbf07323f0c19a852f1f8e14c47e58519001a01740a680d30abe0cfc1bd8e4706f2443c267845d1f9a155c32e818b0f9a227442b84f90b6a474625c83f71f91088e7e280d30abe0cfc0d3837b1c8e088c7e183991f7e04a47bc807d06f2133c235911790e247f2111c00d029a017488b8fcd0aae062c3e6889d10ae069c1bd8fc501a6157c2d4822300fa3de40928f61087a10ec7e58fbf0cba14a419a928a844700340a6805d222e3f342ab818b0fa61fc443b81a706f63f14069855f0b5218c419f8e4706f2133c22e84b907f20fdc7a38fc90432088a88bc1a706f63f14069855f10de3de4907800d00ba05340698fc5221e1ea403c9235030921be19f807d08de0de23d4c7cf11161ea4006805d1f8a034c887807d00f23de47a3821901a2025409291dd1e6500367d88fb71f8a034c2af81a706f6071c03f91171ef24744773800d0e323f0c0488045240900368e88ee71f6e3f14069855f034e0dec0e391b91f9601fc0a881a5054e3f3432e81a30426499c2d885af24823efc318861f0a5e0cd47e48fc70a9e16d4306886f10ee22743f888570f5613e4005800ca3a33edc7e2923101a601fc7e2855f1f6e445c7bc805b034e0dec0e391b91f9605440d282a71f9a19740d1821324be16c42d792411f7e18c430f852f066a3f248e88fc6a23f086c929487180a6102c1ac4811898a447a111d27f0c19034e7e28fc1066e497402b80d30dca088c773806f00e23de47d885591f6e1c64381870f1f863f347e5844f0526197435b88111119088e0698fc1034e3f141c6924d1f85034e92e80571f820cdc7e292711dce01bc038806d1ef23ec47a3814d0ab2034c2ad855d1f923f34111845305264a0a069d2711dce3edc7e281a71f8207441bd85af0a5e3f1c2d8925d00da3d1c0388fb100de3de402b9221043215640a68337252221c443b888b0fe2203c3e787ab06ca063408a80d2a52316d431b860ca51713e493fcfcf0c9a193c93f5271a4ba015c008801f1f82069c1bd8fc51c8e0e341c18fc31f7e14cc21d83591ec249c42a285610ab63ec47e4814d0362086c09281891ef21f3c03a888b1e8e1ea406880951e660fa494552719f82069c1c18fbf071a3f0c92e801f00223f14299837b06b210ec7b080571c8e16bc2d481a90c623edc0e38fb10ab204947bc80751e8e086490f87cb11361f54125928b07d20f9c9388f3290cf2274433525d9f82069c1bd8fc524ba3edc38c9290a5074a0c0c6440b879212e2203c407095e102a949c5290ced49767e081a706f63f147db925d25233f0c1c6837f1dce3efc0e8928980920242408c87310220d923d2c89b0f4949d64458870a4bb0cdc0d3837b1f8a49740e8928101223d84016804900863efc79992790a8a15842ad855d1f623f247e6821b251249d47bc528f83f214941ef923ea4eb46ac1489274a513053419b806901da0a4c0c687cd113a1dfc8db9268a4f3069c1bd8fc50b6218c42d785190a5e3f1c0fc83df24f2201c422886b0baa16d4910525d834e0dec77383831f7e3f1429992890ac23ec42ad8fc908763d840d881251ef24a3c009854500be053410d81890fa61fc440a925ca5133b9c9448fc5034e0dec1c18fbf0a6616bc0e381a900be4a3c0098fb10ab20cdc8d5811d0522112c941922aa51f0cf4723835907924a2a946d15b04954a2e22f8498a513069c1c18fbf250f10ec7b09285824a3de2941c7d30fe220541b25281808a024293ec60d0fa61fc443b52798a663efc28c803f069d49b610c81890f9e222c3d480d1012a49b2930c0431e65497619b811d08960d92914c4d32149489e06e81a28fcf22bc3f382e2859b0dec04841a79f8a069c166807d00e63de47738fb7244e1c64907522780f23d1c0398ee700fa3de403f8fb100ae483c1d6814d0abe06c410c92290f3621143e8921f030a155c2a982911f9a3f2423286dd0dbe186c27f85a8a3c3167428b42cd834e015c7e28fc11f6e478403780711ef23ec416685590dca1c64381870f1f863f347e5844f241619741499260859b01c47d8806d1e8e086402b806f1ef215640a681d1066e489c7e1844f06c62034409889d108a20043e8818d05220a4c1668fcd0aba49747df81271ec209fc7e591d9007649b60748f32a44f01c47d8806d1e8e086402b806f1ef215640a681d101d23ccc9138f6109d649b40c6926f85220b3a913c0ed006e49ba8f0cfc5034e3f0493c8fb10ab23b9c7db927d00ea3d1c02b81b1243e1f2c44d8795010e489c8f08fc2a4ff3f242da8fc6a43f05340d8921ea4fb3b9c7bc81291f86))) (q (ReplayFast.packedGroup 6 0x69604d8fb100e205440068fc10a963edc0e291c31026211443192851f861e8c0d285671f923f3c167870b1f96147431d857ea50b3ec400691c50afe1cf67e787170c62026c0e2807102a2003472386410c763f1c7e491670ace089411381a505420be439e8778a387026c92c8fcd001a3f042a5833706c6470422591c2a38b4714006487f90fe19da93cc00d234e0a4493c525980e2071490a51f1801a152c0d991610b063f24318925923e14a0e3f887d281a706cc069523d81360034037843d1f961b9c7e682a92479492e0a683370f96202c0c5924b06c549fe2b381a4a23f069415082f88c1700348c08fc9029a152c19b81b30c76086c8b0818909ca1f4c3f8881510ee0d8c88f860aa2bf06cc0a691150436457a88fc44b223d49e604d8049067a05340068189043608647e48f4723e2460432584ff06b2038c938c3c907e1499e073809aa30f158c8c35161829a086c31d9160a4c345742c1525d80920ed48de5259801a47562a591d4a4a71f2c405818b06c60a44927c44b023d1e8e15287a2a49b134488c5219807e486489d50eda2ba1612159c151056643b2924d1e30b05491e259847aa483133c23a52358e2e0b3a918c2a70e0a0b3a90ac15124290d3619a851f0699488689d918b23d747ac7df510f866e443a90cc85f066a147c8e55213806a021a907c14d0315471628e91c486c30cdc1488361245547f69109198a3e7152c8eb43618fa61fc41b051c59f96147c21c8fbea30f1d5c36c511f8e961b721b0c81506c1442e03d81510566461a773c815001a201e2a5917081373b9c00681bd01360e8c88f844b238a3f047db91f3100e47f47d881291ef201f42378fcd0dd604ac7b0910b241b0a44874510b8a9a05340c587d30fe22194448910aa3fb476c90651f39f6e3b9c04d911f089647147e0800d0ae2075c03f81291ef20a940959218a38b00341d181bd066e152c02f83631016226c3ca9212a31714743769198a23f0034773809b074606f48c58fb7238a201c0948f7900fa476c7d8854d223e1f4c3f8886502563d8488082a91f9a1bac89d85851f7e14748f5c43f1f95476e0a89240a23f00342a6814d037a062491a911ea38b3edc8c5800d1dce026c2b881d700fe04a47bc82a5220247f28d6c0df0055462e0068ee7013611f42b88fc107823edc8c581d7001a06f41d18b61089a3f3422792491ef1462e8fe81291ef201ec1529100a21f113c1b1409b9f86026c8f98fb6900315b42b28fb11f921e6e0a691da8137443c7e18ee7001a026c1cd8fbf0f36119c943479b9f86026c1bd84988137443c7e18ee70f363d8404d84672509026e7738fc30136443c3cd8f611f6e201c018800d037a04947bc8499248e3f344008086900f017492681511f6120063cb879d113a1fc44008865100d1e6e8878fc301363b9c00681bd1f6e1e6c23284671f9a3de42a4805b1f8a2d9c8d691c49f8b00343738fcb04fe0b423cdcfc31f6e443c04d8ee7001a06f43cd8f7900fa03c40908291054a0aa47d88fcd029a153402e818b0f9a1f4c44e87f1100221944038b67087a1b9c7e54807801a06f41d38fc51f7e0f5419a851f23d51e6e00681bd00b6201c7d8879b0ad2159421e8fcd1f923f2c37391c922ba44523cdc00d037a462c3cd8086a35b483c1d38fbe8f3700342a681bd0f3a1e6c3f8884510ca1f4491891aca49b017402d8fb11ef2490615290cca46b153490f523180f20cfc0068379074e0ffc7df8fc92403147c2a3863b0b05443e7e18ee7001a06f47e0838f221e3edc38287111f9a3f2c9189234a35b487c7a3510f9dce3f0402f800d071e152c19b809b037a443c7d88fb7235a112c1b18813108a1f44937922aa35b3edc7e0800d1dce0e3c04d81bd0ae246b47bc8499077e491c7e69231240248d628e86e7233148c602f800d071e47962a591e4a443217444d880b06c1443e04d8fb7221e3de4901c2a5059d443e7e08ee700be480c0928f610922443a90ac56b249d480e7db91ad2387117c7bc51ad9dce00342b881251ec246b424c50f38b7212e204dc00d0ae207748f9800d0ae207740eb90f31ef20a9404d911788ce047a04dc00d0ae207748798f7903ae3b9c7e0809b0922117e152811e8137017c006838f0a960cdc03d81510932112c1b1880b11361e549018f6101e2118c02f8e4708be429488b802d2386026c015520380be00341c781bd23ff00c404351dda3fe3f32879c00d0ae207740eb8ee7037a016c0928f6123ba01fc2b6920306f60e9c7df851f100e11947e68549241e47142c186e70c6219047e78fcb21e63f1a907c035001a06f4902c86321eb21143cd8086900f01fc2b69203074e3efc01a800d06f606f487a8fcd001a15241d38fbf066a0dec21e92151f96201c373884510c6471287ac151001a06f415386dd230e18b47e485470c7643d2901c33f001a06f47238379099e119422e8fcd097215241fb8fc90c7610ec87a839b1f7d43d6006843b09d63efc2c18335006a43d28eecee7024a3d8402d800d0ae2443c8d6c43b077d443e24c918b001a3f042a58337071e443a8c5c0352449445e006854b066e0e3c24c910f889649641b14fc5801a0e9c7df851f06f615248e285830dce18c4320863b1f9e3f2c7e38fc90f5314dc2db873b0bf10ff63ce918b0b05088e8c5879c834f18b488c40d38c82) (q (ReplayFast.packedGroup 6 0x46823aec06b22e5199e394866683df054c0f747498e4e1d723a2c7270ec11d0e3938762834705440d141a182a206820bfc14f02fd05f60a7817c82f3053c0bc417b829e05ea0cfc151033d170639585c08e831c943a2473d8e4a1d0a2bec7250e810de619f837884c705541314177829e05da2aac7250e910d6619e8358856701ec15941a789a6069a27ac56910dd11ae03d855486bb0cb489a421180fe436204dc33d21f500de17982ef056d003604d800d1f8200dc0329268819f152c19b91e706b9003604d80cf001a1b941088fc3075e13d2006c09b019e00342378fb682731e943ff400d9f6200340d9800d013604e41d58fbf075e3f0c1bd8fb10a9a033c90c8f6101e2026c067806f06ce047209ccfb1001a06cc93380cf1e8e15f4235846d027115f67a38063001a153419f809b019e01bc1bc857d0aca13947e482190c7649f440044f588ce126209cc06309ea00342a6814d043204e4904457d8136033c037833f06f215947e4800d0a9a3d1c03181b30c76471c40044f78eee1a243ba44f581360034723851d0a3e3f2c2198fbe88df07148ed4211819e003437586ed1f6e3f347e5846f0ad20aa4147418b8a9a0534876818a819f033c7db420d841a0ba4108443380920cfc29e83590866102a0d2c61f0ca904e60068e470c764742067c09b027201c40a88f79001a49640e28fcd0a92033c7e18781006e069419f856d219a0ebc0d18291250202441bc821301ba3d8401680490086112c7a3873d01da3efc7998095066a03443d387ab113a1fc43bf8877112246dc27a84f70c1a1adc7e4857d0c3e24823c0c09b0272071403881511ef201a40308fc11e8e15b491340cf81363de4067806124d1033e04d8139038a01c47bc8037024e3d84940837b0756033a09ccf791f62499c09c8f468c1718cc2bf4139801a06cc04d80670a9a053493640cf801a3efc28f8335006e054404d8fb7038a433414881a51f863de492c8fcd08a21bac2a48e47024e3d840748f3301ce00ec7a38095019e0434305857f0c763f2409c87a28c17217c42e889d11361dfc442800f09ee1ada067c09b006e01cc7db81c501d23ccc0738f47012a00ec006851f066a05442b681a30426033c8e587a688f30254068434b8c3e196215ec03f069906967bc809b006e003472391c501a63f342a48fb7034a1b943738fcf1f960d2c7e482bd1f6211a60d9916086970ebc039833f0aca46d41bc845d07ee12e215ec0d3075e01cc19f8151038a15b41bc81a308c2069c16886970ee5069604d803701a63f348e2800d034a06cc2a490ed2391069604d800d006e034c7e68549075e01cc7d88151038a15b40d180910426010c06e8f331e8e025406887ab0fe2219494240d3875e0cfc23282bc806f00347e081a5006e034c1bd838b07023f0c7df84391f961b9c8ee40d3806e06943728fc1013600347db80d31f861bac3768fcd1f963f3c92c82a90cc2182c7d840d3806e06947db923d1ec247140068fc10a960cdc2348fcd0dce3f3c7e584391f7e00fc23c8fb1036645848a78fc911361ffc42e834b01a6160c1ea8fc70c621ea23adc5b70bf111e601b81a51f6e026c37281c5240511a68e28fb7006e0694372800d1f82152c04d925908d20aa47d886dd0366458423c4037834a1b940068fc10a960cdc04d8f790eb63d8407681271f6e3f0c3c0837b070215f47df84391f961b9c7e68fcf24b23ec40a680e701d23d1c7998037236e1e0c42287d124f11e067bc875b1ec2049c7e191c51f6e03b40d286e5001a3f042a583370136391c3c08fb1238649640e2873d101a204c7e6889d108a1b9c3bf88751f9610e41688fbf04f200fc3d18fc901ce03a47a38f33236e087427a860c8eb73f04006875b07160e049128fc28eb73de4006875b1f62202c3c0cfc1001a06cc0d286e50a960cdc77387f10fa648ac08983631026211443191f11f9d1d6e0d28fb70dca026c0e292591f8a3f321f3c54b2496440c8cc41a5801a3f043c08fc3071606942a58e470366457c7e490a31ec248647df8fb710fe226c42e85850b0e47a48c58fcf0a3218c47e38fcb0e7616dc38585f90ee20f9c3ad487f8f023f0c0d2800d036621fc7bc8fc1071605342a5833724a5428e04d81a5001a06cc43f8f7900de3f042a587811f860e2c078924b11362174910487f801a3f043c08fc30716069409384eb1ec2202e28e851f23d51e0640587811ec11f2e29c92328f031f2c04d800d1f820e047df8781034a06cc21c8fcb1f6e47140a6854b066e03a40738f331e8e00dc04a821903121f3492a889d1f9a1dfc32e800f01fa21fa3c0c1a5001a06cc0a68fc10a960cdc04d8f7901da039c0748f471e66086401b8189236e1e043e6480b801a3f043e5838124491f2e8e281a5001a3f042a58337036647f2275c14d0a960cdc8cc885d11361f2c40591fb031509de19590a2834b00347e0809b1f6201c40d2837b07023efc0248091038a3eda0d2c09b1f6200347e0854b034a3d847db925923863f34409884510c6223c2758fc3089a09dc04d92591f9a07140388151001a3f3c3858fcb0a3a19742bf86b70c760a4493f8fc884ef026c0e28e4704ee1e8c04d80e7080d13ae8e18813108a218c04d81c5001a3f042a58e4709d615fc7e7871704ee1e8c31d8fc88f470714038815122ce159c1128227223d) (ReplayFast.packedGroup 6 0x11c7658541076e05f40bd907d0612152c0738f5d00ca45c4409886301d216247a181b3012a40847fb91af0f4642022c4c4331fb241e442d908322464082236d0f710be160a219c0e720de49ec7d392991eba472c0ab9079254203a47a1820d03ea10cc82d838511363fdc2c483b708d9162694c806f009202440e4846d8906122c83e8521019d10ce83c80e900de012476583ab01221224241848b17ba2f8c23684331fee162483e927122bd10ce23781c908661c7a950d2a100c601947fb92a520b54a8695092a7254641f2953d079073a19147bc841b20b6208442a8fc31fee4a962379020a547457c1e480e907e14876211921ca4f703a493d52a186f60eac1db905b1ef241f293dcf5d2396055c83c8f43041a07d4950927b20de4a8c039804920f2408421f9083012207440e2907d1fee0e743768588a547042c83c905b08ee113c1c28bdca5433d0c0fa8157041a042c8e5907907560edc047905b08ee41f422781b91631472e82380410a5a41e407380e91eba41bc7a1839103ea0f6c04a91caa53f20243c48160a53b01ac2ac879aa52b3d0c0fa9294a53746842c15299837206ac83e92979fee11ac810529583720e5c94352918c8a41ba947c20302ed494e1bd83ab0762411c83e906f0366494a897c55b225d495610d925520b54a2e023820ca50f14b48a090c723bd4a1693d8fa6a4ff158429a925b034605f413b817aa4fb15040be527b824e3dd293cc2ef041d49ce2a0817aa4db133c92252698876411a933d21723bd49561ff9080a4a715340718f430c8a3f32925d06f208e06cc7e58f5ca49301048ef4fcb8a9a3f2a869c03b012a0f6c77390d3014d48f62a681b5031148de3f18298a4671564035821b111948ae2b680dd034544e62a5838722e2203c8a1882510ba44e2913c229244b159c87552218452222a7e6cfcd1dcd443e034910ea43f19ec28b4201840216ec8ee521980760f6c861520989b61fb442450c3882e208c41090cf2286430a09cc095007604e28f5c09502730f6c09c44e589ca47aa8d7c065056208748d752038ad6068a7e0c25f0ec522462c388911f8147f60f68516a3f712b42598408a3ef43142c351f590be15fa8f8c821082d47ae10e860ca3d314142fc51e78b7e477604c81ee857b0af4862857ea3a3105c8898ee6a39f149404a803b03f2472e05390d3229122462418b7a8f4f0864031809500760f6c06887a70f4a433c3d088212292029c20b84e3048a22428e3c52f0b5516260d98588a38b0f6489e51c3a226105a8e0c3c907d946de19682f8a36b146c31f857e9f973f0c3228fca8b133f0c32288550b1146c68b886392491468642e9197a2861d728c5c3c9226d04e606881390691040e08180f89dcf00ec773517f8c62105a8bed17315ae043c67051738226044455a5167a18a0d1a89cc4170b060f5489c516184320622442c559043222128afc0490a660d628aec61f080d456604a8891843222428a9c55d0e0616ba8a7c03f23b144e628c8358a26b45c48f18586a25f19342d4512d8aba1bdc93d511f82a2159c92d802b04ba03e27dccfb903663eba889c8251005162642e85878b12138c2c351038a7249c287dc07310ed43b61e6809ea1b3391425c50b7865642da3c1c7830fa143361ed9148a18747dc8a450a38e1a111a7eac41316c93f3e037811c9f9b43147df4fcba2ba3efa7e4cfbf0a3e00fc42f8fc7a19e477a7e2c3d5082d3f0e03182190a9a06227e0c41b104e218a7dfc51f0b053ede2b283789f631b9c2c04f798a9619148b8915908353d868fa87809e8f1c4c24c4f33843202542ac88909dcf0f6c89e489b80ca226a446c88d0eb9391e29c8358924319143218fd4915f12b4259840491470cac15b489d815600aa44dc75d0ab20864446489785221b8a448c0d123620622446c81525060622445c56703452216939818c90ff0a4408f487b8ada0de243bc55f06f121d62ab915290e30cf443848738ad645fa219c3ab086511a62a6846890df15348af48658e5612e242dc38b2315216631b928e90a3017490f484f867a473a422c06b246d210e19b91c09083052c889483f8e4244b241ec725227120ee264912e827f04d409f4145826a051239cc7210e71058e0a5816282c3052c0b04347866a0d1a1a4c33506910d3e19a834e828f04d40a34143826a050a0a0c135028106360a6818c830b05340c24363866e0d8a0c4c14d0311061e0a681868e9f1c8c3a747558e461d523a8c7230ea11d36391874c8ffb1c8486147358e421cd21b2c33706c91cde39087368ea71c8c3a942bd872e0af23dec7fd0f791ece3fe87b290032144400481f90a2213a3f8c851103d1ec642887b08f0f1fc43c347ab8fe21eaa3cec7f10f391fae42287ea8f0721143c14813908a204a40ec87b10391f7644b87dc8fdb228c3f6477b91461dea40dc8a31035202e457880a8fc322bc3f047e990e61fa2416c8731119209644588248f4322743d0400f9136003a27cc85b09f120ae42c84f88957210c2554829907e12aa405c83b0955200642084aa8fdb20f42554421905a10823f5c82b08411fa6414842085c71fb417147d38fd60b8a3bdc7e905c5003e3bd800e8f071e0c00747878f0e003a3d4c50d0bf50ac603282b08f0301ac915435f871a0d7a3bfc14f232d1d8e394917c82bf149c0af47618e4e)))) (q (q (ReplayFast.packedGroup 6 0x17c7fb905b20de18e47e69047258e4b1483c52c788ce0e9c43d52c5801e3ca40958f7520420a9487452c3a56a003c79484e51e8600bc960c79f010d4af695a800f1e5213947a1802f0f3e016c043902125823f641f4907d0f2e433c2728f4320de3b9c8238055001e3ca4840879f256a016c95e851d210614643ca885504fa05f40df879b1fed4b060078f2900b64ad42728f4321020fa483e879f0a4241bc95ec02f0a8e18e41fec3fd010d4ad61f4907d2553003c9548f2888bb118422e84b889cb0fa483e800f1e521394954c3a120dd4a5e2c191b18c7241ba436c79f001e021c79444e5a3621e7c0078f2901ca3d7402c808701ca3d7484083e920fa151c3cf8795237e21b4431863b09ca160a93fc1bf204149a60fe82f8a363003c7948031026e3dd2866c43f20f2216c841482982563dd22a8c54723610fa60078f2907d2416c442908107d2416c3cf855124663fda2a8c829208e42041f4905b0aa2003c79492b50f3e3b2c03b90cd1fb200cc8ab50cd80aa49fa414d08107d2416c2a8800f1e521e7c01a91568f330f8c40e882887d3003c79483e900b6017494b8fa687d34aa495a906f00f2003c7948ecb219a1e640198035005e3f648238f430752026c43b83e9243943360078f29073e0e5493490788f334204837863d0f3e003c79480870f2e1e648678825219a4af47a150cda58201440298fd9219a411a960d2c1082d49fe0e1927ea5830f541ed9047257f14cc8b1479b8aa61e6a95ec0e5256b42040078f291eba016410e92bd0f4a034404a8f43026e3d74810800f1e52420495e8855256a3fdc23592a6a57b408495d800f1e5201643cf8795010e49be0078f291e66416c9478f7524aa411c21d926f20f1495600792551e514aee0078f29005a00cc0188fd91eea4ae60e68535256f09ec0be52b58aa62142959c52d2291433629690cca5631544957c02f22ad4ab61e585c0a557095c15c52a9a51e3dd28b4d1690311472e2a891568f3f1e7c8e5907d001e3ca40d881b71fee40847ec846b00a24a9e2198fa6a54b04ac83c52998abe1c641d685aea51f003c794812502563e9c42b9078a50b221482d526f873e41ba92ac39520dd1e9e0d4800f1e523b2c29a817d24963e9c3d3925380f649fa925c00f1e520494810827b1ee9472e00781bd1e51458e1d48358a2b315b40d1479f801e3ca43cf81b71fb13cce0078f29110b0e24837479f801e3ca4810879f0f4f06c47fb479f8352003c79481bd20fa14d4235817d1f4e09ec219c1251ee904e613a928e801f03a400781a9204207147fb91591f4e019c0e8907d0a9a072c7ec8f43007207d442087bf10aa45847ae81890436420487b885f08660ffc82d906f01db19141c38582801f41bc7a18139001e03b43cf809106f60ebc1da83b920b6411c83e86450a963f323cfc00f1e86012402390471fb208340fa916281db015c039807100da416c7fb8f331eb9003e7a181392042003c02483b50122015c039807100da416c7fb8f5d0366025483e88850e3249ba007cf4322b23e9c823833500760f6c8e580e71eba0254030800f00e601c482d8ff706fa1e9a007d1591f4e3d0c94080911eea011c0768fd9029607d4007879f014d472e09c837b075e0ee482d907d00d2191486151599e8604e48ac925d208e472c1bd83b920de41f41ed8ee70c8a470a915c825082d472e7a1813922b2497482391bd008e3f64106929903ea41bc8b1c3db07ea2c5a8acd0210352072c0e881c51fb241f47fb852103ea15347e287bf0f8643dc42a87d910be3f0c7ae906f0c8a160c125838724a9434e03191589f8b00e40fa91408f470ee402381cf237916262258364886704e428f851d208e10e484142cd8a7e05f2101c25706560ae209cd0210b1241e42198fd902720b347fb827b08de4a1209cc2cd1fee472c83e8589254a41bc1d590471f8a01cc2198fd9008e3b2c0bb81f1027219549108f5d20421e8c10190d31e85224612591630b0d0b362c492a50756472c83e82cd24a6492a09cc589254a0eac823907908663f647e2804702fa14fc84191cb20fa1bb427d817720de191416680731d960d9c44881b320423fdc2379277034648ac7d382a10546084c0f28f5d00c20be410181391e854a962c480731f8a10cc7ec92a1808e024293dc3092161472e7e2858900e610cc7ec804707620242166cfc50b1201cc2198fd9008e0b327e2c4331fb2072c810458988663f6483c905b24f641f41c580e90b1206a40e08ff71136472a2c4cfc508663f640238f430b1205f418492a08b1341e482d927b20fa0e2c2a5858908663f6402385410a7e411c841803b23b21ffc8a1910f237a3e9a950cfc5216241e482d927b20fa0e2c2c484331fb2011c9518ff72542472a951c07101214a860d98219164d49ee82d907924f60e14837527ba39641bc2198fd9039e011c29a817d1f8a162482d814f01d201941848f43041e025417981e9235e42042ad85ad0b5e18c490c9047067a145c34887629f8b162482d84331fb2011c83c80e701d23d748378f4300ca0e147e2907d039e499e29a817a9f8b152c32291712432203c82388251f8a026a2c4d05b0b12023c04584331fb2011c76583bb24fe14d47fb817d20421624823837b08663f64891827b21063dd4294803f24cd472e0738f5c8b13023c1bd84331fb2) (q (ReplayFast.packedGroup 6 0x416e19190478d521d4241ac835116d1fc63f888a8a04322943c686f29fef08247ecc1e90bf13e9e2208f7580a6391a7aec05102ed3ca6085869d05713b2e0c7822a8f3f14d40bc44338a5a3f121f4c535008e05ea09cc3b121f5004603a9096801f04e41f4800f1e523b2c20083fb002200d40189047086a3dd2008c01107d204e41ff905b001e3ca4837838908664b02008c3e902720ffc82d800f1e5241bc1c4879f00221e548a1875d1fee071c8104f4381e2220a799c559031121b63e08fc488670fa409c800f08663ca23cfc13907d2003c794879f0867017c219479f82720fa4219907d0a96003c794838f10da00d482380311eea45c483e881310c61e7c21d90cc90db003c794907d071e152c8eb886c89cb139417c48858dca161a3d3c077244d004609c83e907fe0042275c54d0a420d8632285828023416c1f48139044e3fdc2ac84eb001e3ca40088fd900660d82275c13907d20ffc799905a802304e41f4800f1e5200441ff928480230fa409c801108670ffc82d4011801e3ca40088f7500620fa409c82271fee15641b0c79f22ad0046008907d00a24ae48104011a0420fa409c82271fee15640078f290f3e004413d92b4802310cc7d380111eea3e9c1f48139044e3fdc2ac800f1e5201743cf84eb02fa0d848d544eb801e3ca4018921721090046008814f0272014407891b102fa05dc280802b22f2025c1074433801e3ca41f48139044e3fdc02e879f024a3dd402884ea8023003c79483e90272089c7fb805d0f3e004403c807520b63e9c219907d071e408492584eb82fa146427586e505a110ce09c80751f4e004429a924b02f9089e03b92208273003c79481391fee089c21981ad0f4e01447ec4433910a003c7948f5d00b210cc8238035010e1e5442a81391fee4584442800f1e523d7402c8433208e00d40438797219e138c8ef48858866495482347a7844e04e47fb800f1e5206b40da8fd920424ae483e443388663d0c09b82268867089c09c8ff71eba003c794843320fa06d42a6843f210614743d3907907461bb496282230b091e9e21d82268867003c794802f044e014c09c8ff7087641e4219905b0ab20e348ab81ad0f4e3f62219c533044e014c8b183c9044e14cc029916301420fc2113c22720410d36026817a844f3dd40078f29254a003c79481251eba089c83e800f1e5200c402c81391fee06d495480870a9a488c82d83e90f2e433c7d3807d08ce3edc1d3834c844f003c794803102723fdc7ae8059044e3f640d6928f20b615648b087d1237e22140434227839a14d41f4855b001e3ca401881391fee3d7402c81b1251e04ac82d90790ab21c6442885af0fa20dec87a4139801e3ca4113907d204211ac7d38433044e41f4810846b001e3ca493f8fd9036e04e49379046a4ff014495c526f9f4e003c794843b025241e209cc3e90272089c83e902124fe420c29592bb001e3ca47ae805924de09d2948c52d249149fe29881c70e1e2282842c51924fd089e11383e90ace4a440078f29210a4a9a94ac07b054a496a842c22707d2159c842929180f6496c1529020a3630144140830f02ed42169548227001e3ca47ae80591f4e42148d89291005a00cc01a8fd924fa411a948c00f1e523d7402c92a9037a021c3cb90f725223f6493481371e854a46954800f1e523d7402c81bd010e1e5c86782271f4e42148d890830a3a01440be927f8a82477c82351b1a10614740078f29037a0994948879721ee49fc0b091b0a4ff003c93f8f28a523003c794808724ff00cc8d8d24b1fb1421611388291fb2003c7948033087e10f409b9047252a41e2414c0510a7e0a0c0be4227a552003c7948f5d00b206f41139085208d089e1f4822720b601fc0078f291eba016476592bd2552003c79481bd2362021c8df8863252220a28d8c00f252e3ca2113c00f1e520e3c2a58f5d00b2475c9574139801e3ca47ae80590c6204e40d482272362416c151927ea56b488c7ba51b1a3620fa4765807f256a4af683c83a710f60fdc90e52b5a3624aa40d48631001e3ca495791bf10c620a62c386ed210610fc41452af8352003c7948087252f00cc93fd27f1fb149a62908fc4a36306a40078f29208e0e6c842c0350a3e09d60438fc70f2d089e11383e882733d741f48139044f41f432690848273003c79481bd0c620fa42b380591d96408413a81a124ee496c113822520b6006c00882a31fb204e417c827104c613fc0be4275a042003c79481bd0c620fa430f8274a1031fd419945bf8fb2092a09cc00f1e5201641518fd9027216fc7a142a38a960e3c840427585420a8c1f48567001e3ca402c81a30032004403f905b071e152c13a8fd9210300cc29083fc84eb3b2c13a85bf1e8604e493445bf8a96003c794838f255d09d60bb817b04ea13f40f782f889cb16fc0f743e9a1021e7c1f4907d256a46c47ec84e50a42151c94b44e5a57a3e9c95a84e51e8642041f4907d0a8e1e7c0078f2910c646fc96152c78a42151c31d846d1f894b160178059010d0d361a69046a3634b143ca885521021e7c0078f2923623fdc02e879aa3630fa483e908123624b148df8863256a42041f4907d0a8e1e7c7df8583208e146428e80552106408413e81bf02f9476e0df91daa58b4af47d392b509ca3d0c84083e920fa151c3cf800f1e524b0e961805700ba) (ReplayFast.packedGroup 6 0x1dfaa0dc329211e22b4266940d02861a740858474a8330cbc31481932179505e25d841309b950569dd853b02fa504e083813ca687095c0849342a823133444f908f115a0514a07c21d25f550361948750a323063c8c85079899241e2a05c4c509b5502608486910889440e88183eea80f064c30c90bca80b4884a01c77921b5500618493ff817604f29efc5a327bd4ff608784e0a7f737b425c5127a24e050a9fcc4cb0222050a9fbc48309bd4fd626d93f3a23a1d42765c32b1d954fc624e849b063a1a9c9698750a7df1a2c39e53ed85e60b9c0b2820aa44708b41188097244542161849085050d4fae18482c702ca421492a53e98c4e1afc3a453e78bee43429f2c6210a2d1e4e3c98144a7c7170c32b53e1865e18743af44e98d7e13a29efc0bb061e059416390a903ba0bcc044808d050a03fc8bc53dd809a081c0bf429d8a6e4e0214dc29d05b60a6a91ec05d24794a4686792908c17146c30553db8272133c1d8915f0846102a9ecc3c924394f5e2ae87010b5d4f56246848b090e35629e9c4650db94f462a486e70b09498613381608aa301ac2a84fc780823f1a0c4d2610311258e4b1862d13f14f3e0f8824aa79b147c1cb8468a18f14b4863529f8a5a010494f53cb80da1012446c06b1119431e02090c6a53f4764133929ea79312448c353c7808214b48a05175803e45d2863d149218e45029e2c0dd045522362ac888ca78703942045299838e4a629e0c05d08d14efe0179242a77b16dc3ab864b0c5d437686e8736a77701349dd52938f0a4a4a9ddc53b040e05ea9d3c06d274d426684c9140a77314b402087c18f8245029dbc03524854ed60648404a76706b404353b1899a0512889d11322914ebe28d81b50b054eb62bf90c51dcd4eae8488332a7531c4424c515980fe45627bcc3871ef14e9e0398404a74b133495e908d22654e8e06d80eaa743086458652b187124ac29cfc21b251a1e6a9cec6c108e110ce020852d0866431c8a4539ba4d216fe2df87c2a7330cfc201539387b64e4a9cbc61f04594e560738404a48706c4921539386fa00ec20b921910460024053c7a1014d4e4606e80eaa71f18f420b538d8cf6199a9c5c2090bfd46c626691b0a71303748755387829e00aa870d0e10bf54d0e1618288a2ab01449a1435f80be45541af53858a1a1802151c05f054546be04a91aea4d306e4934538380be0d8a9c0c5b722d54dfe2a486eb0b094df60b78208a6f71a243a0537981ce10229bbc5050c014dd63c484f8a6e70ecc38c85aea6bb14fc223416382c64d743e35371812a029a9b7d1c322910ff602f86410a3606f41c7854b07f94db61ff80eaa6d745248b28086a39f0f7c8e7536990d643e48a4536781ba08c29b2c0e704614d8e263932ea6c30874125535f8ac2068a8adc21b0aa60174125915b03114d7687c834ea1ff086c87f535b811e16941df535986360cca9abc08f03ad11b60dc846d10814d560888140907b0c3441e417984fa05e29a9c5db0bce145a9a8c5390a6e11029a7c4bd21561cda9a6c76d25d14d2e3b683132636434433d933ea6931f943fb53478e5616f62de84b8a68b108c2488442a6870a0c98c534183d608c299fc5e50bb2145a99ec6830d2a145a99dc4c5208e447426d53398986131469b50478646411a99bd0e709bd4cd609e843f07e94cce2c6836d0775030e061813ca66312cc2578474a65f0514996d0e709b54cae456908f06524bec0a2860501921032923c4cf248e1032994c423099e0d9c24891a308e64c9e34e810b23494c9626284c715a54c8e81b8f1b0706412a990c18f045d4c7e06d8373080d4c763008654a5831c84960531b86261d0298cc53f02fd4c5e316822ea62b0cbc119c6c109a21d12117c23305de08ba989c0dd0c3e08c2988c76b0d821d82910c6c1034d20fe25d9221107d4c3e2f583eca61b063c15d530b8c3a4c1a960d2c10e6d4c2601b822ca60f0cbc3a1530581420f8a981c4bd0ff910ae21580f8a60301dc0cf52ffa4ee101a97ec60725f70ca426687528f231e4437952f98606056413751ed87a2027a283c50723d94bde25f8736a5eb1bbc4598750a1df032487752f38a7605e2978c6c30e891f8e3bd87e305294bbe129826aa5db14fc29d8554a08f131482352eb8ba612fc39c52e986264342973c4bf107d4b963b5861d23394b8e16d826ca5c3187c06e8408a5bf0dd420352518a6e494296ec6050ea51e463c88898a5b70f4406b809ea5b31b3436992d78bd2177428b528589924a1296ac31d0ea14ae633792b8a5a720d422c52cb816e4b2a967c1e501ba18b496752d183ca4b3e1978230a59b181c3a952cb815a00aa964c16503a54b1612b8288a58712bc1f852c1900222a295ec4cd20b51fc63f883e0a5770a648c1d1830ea14ae612990bea56b060414b50bf860a42fc39a52af8fca1ee2954c56703414a9e30e832f045a01dc11852a5915a1d4a94bc25d084e03e2947c7fb11314a163538750a4df14ec0be525582ca0a1a925c42308e5489e1b88516a44701dc01552219152207c26b521783964a823f7c7230d6a094c3f751d7864e0ca454751b186521d448b1d08d028943ee35486b51b3542fe85f826ca1eb424c3fe50cd851a4216179820aa107108c220507d81361102459c78d11651fbe3f78754885f10bc25c50798d6a1d42837c1130531))) (q (ReplayFast.packedGroup 6 0x5441165561a35a5582ab8c3cf243955be185944b2a9b0424aa6556da55e0a528b1d2fb065213348b1556b850a552c0bd5569978630149d28c00aacf064c117522f8e5648ba112c225056d1896312862b0a2d5596211849106a21102ab1c5050bf555861179341033200aaa2bc72928ad557e025804d051555767df9291a522217aaadc68b0ece4c6a335c66b0ef952561859494aab3169432c506f8d5641baaabc423088e111424887caa3131a5c8c455558f721ebc0975553829e055414352278812101c1e79226aaa32804502802aaa9f1a448c4554daa960d341425343a6861dcaa59c4cd0652423c45694b2a5e30cb4978554b850a14fc14455498d3a11eaa13c10923120a2c12d9426aa8f217c2c05475850e14eca3a554583aa077403890eaaa8717ac2aa5541a50a22dc3dd93f8aa7f1c949ec553d915a5032170c31f115a1f8417087e6a12b124c84a553b8d860ae2a9cc68f0cfe508aa9bc5690db554d62d1865a813b027417c5533896a110aa98c10b025d449e2659126aa4f1884a93552f8fbe2182a96c309041a0a0c09e420786120a0c103813ca9ef45d4875416f861205bca7b552b8ace18baa94c4d30e861d143109446aa4f189c99e55258ac216aaa5bc69d021652daa91d3a51a7554860de81b11fc1518ea3187b8aa3f0da4203551d88521aec33f9476a8db4b5ca368516a96b0ca426694b525f5546e68286a719f154661c08f0ea11b0ca4846551784ae0ad2a8ac89f2a2722b483c55118c9a101aa87c3c9081954362c78516aa170d9ca84c4cf0805541e1798208aa0b15ac03b81a2aa07157436d53e589a64fa49f28742aa03132c1949079022a52d2a7fc327250909ce13982f8a9fb0c240b78105050953ee12b86c3056d53e60378120a9ef010c10454f5a5f622dc3dd94e8a11b079411590bd0192181484693b0a44b01c4912508da11a4beaa33c32f28cd53ce26492cca5bb4b7411754f1821e0a62a49c2c10612059412b9492a9df186c8ce54ed899e0cb436a94d6a9d70cb4a4d54e1a5525382a74c4cd2265539e25f83dd0e6d539624984232811538e4578472a9c308449808406a853095ca5282770e5250a2a6fc31706651f163e28676a9bb09640788284a9b70c0439a54d98daa1d92a6bc61b0ec95356345876d2635534e0c0822ea7df17b43b693ee85c30b843a7542984ae09dc195872b28515346267887a8eab18143aa54cf82ca0832a66c5a10781519e314862328cd532e347816d051553262f7820ca5bf18ac01591ad25bd531e1778764a98b42943a354c38e4e1c946d8549b8c36526aa60c76921b552fe2699244a97b17ac86854bba87e22e2a5cc367080d52dea0694b5a11a050aa59d40d1e52050aa58c5a30ca552be0aa946aa95b0794197861d27c2496c2b590bca957066c85e50efa5f643bc9d854a987be3feaa53c72b03d20be2a52c30902e21a3c14354a3819249b2a50c6050ca951fe361947ea93f031c09e549d8cfe0a22a4dc4d30e8549563349254a33b1dac8ce54998b8619a484254438b4605940ea42e185c2088414b5403a886500aa4bd0930e6d46b607091aca14309648505495820a030aa49c109050952461a89344a91f19743739292a91b01ec0d1546f81fe04140155469865a095c2d0876b28de4674361946906ba183c30a82b7057245d48b580290239522e18d93ab27f152261a883f4a90f49cc224518986164622a42c31906362a52a41c6990a2d5206089812ea8ff134c3a2547d82263e22a3dc2f305d247f2a3cccf902222aeaa3bc25b0ccd4a4e949914ea8eb0a1c144805102f551ce4a289490a2d51c62e68beaa8df096c33f9120a49b1b04926546d879e1702a35c259005551a6347871ca8cf0c2485090b304b6145aa32d3bb0519518e3d78130a88f1b4ca23525b845a496c11851fda16647f417c546186360c5c55d545b8632516aa2fc1810535496e03b925aa8bb49cc14652d98c36134c19692d90ec9516e18b8c2aa8b30424146545784b60be2a2ac33d067e0eeaa29c4ff09f61b7aa28c2f9216607a428b539986824e62a27d3ab226551361a883ec813b02740f7544b821204f2a24c6290a2d511e3668516a88b1dac86d54438d86069aa20c317215550fe3fd8332a87b0c3c063820ea877031c93854398c3a194aa1bc19703a950d608a84cb02854fb6184816527da0a3297bc5cb25ed50b624b8109285950ce0b681dca86307ac765542fa4e605ec02383c2a85b0d44224542b86164d0aa14c517284a066c15b542782da145aa12c6bd0d8e145aa11c6110c2e145aa10c4cf0811507e30986190a2d21b60db886ca4330df490c48118e4620422a8c3870aa14ebe2a693aea69f0c049a7435f871a0d7a275c1b909d503b62a580eca4a7070c9294fcd87263f327e5c3931f954d0e3489342a59b0c9c96651038792440a305c5470c154f4628e93d0a4c314ac930535589964d529b9c53326e549561849254a58f06e496342a383760a8a943c041250d458603191608fd70cec3f547e986761fa2210c33b08415036266940ca0f30c8c83c53ef861a4fba9f4c4d327d14ace02092b2a77b158c9de4f3380d63cca0bcc53f02f148b61cc922ca83b01bc8c752eb860e4baa7e1c1b31f85210e0348842a7bb14ec9ee527380aa49ca1f4c1cf07d1457e1db915e90f701fc43d477f80aa) (q (ReplayFast.packedGroup 6 0x34d2b3ac11f01f159c60a881d2acc70c9461b565ba09241741c78f18a19b0c248665265a4ca100aa41d4832cb546de19686cd2be53fbe18083329fa3439c0a14fb3898e4cb40a14ef18e4e095c8db4ee99fa23ba40d781bb1de13ba677481b51f653f467e88f25035a3fbab2cc5470b054e1e1678286a63b186c26994ed065a0de43698764a57f12f425d8aea8133134c39390a50616512c08480990ed21dac30d966d248a02d407480bb0156102420384b3079e4afcb2c931d09324c7c2328467270e1d9298ec3a7075a4c72b2cc61b257e11f426982cf2ce2126498f846508ce44643b2821105da0c5407c802b029e59640eb84c70ae2598cb3a83332cef0bfc1808950aceb24d44da89cf135a59ce207883eacc7053c3fb87f90f1a207cb3184df141a103c4f75671874e169498ec4470caa1a6430052bf8886111495f853d263959be25e94daa70f0bb414280f9270d59b618580e5289559ae25e84bb1a5559a6185946ba16651ac17c5667826e03aab32c81f09b9598e37986f10cd21a7414682ed0ec959862f7943a83df0c640f7565f864a0c84612565d846e31049738c36acb7298c546823714ed596647188ff1182235cb2bc5d3269d595684992e6aca7131c18d8792852f0c5c14b565189122e62a2ed3ab028907f6192936283df0c5c54540998616186c269872704ae0cb417c90b30eca1b34369944b01ca07f4269861b0812134c39390a506160cb412b82f92896026430d8765216612cc1e7944703de1a64990945ca907520c52f823914b9520e11e824314e14cbe263831b265d07f6a53830b0212512c0fe90a529060a32b27c81f09bd593624586f0ac9715c432a56498906122c69950ef915a423c0f2832b21dd087e1928135043d569e33e95a6ac8f02fc1f85645881212e42128624ac870c7418d8afeac77044424383252c75590619293f8a4a34c6c92892e8ac7f44c43a0462b833618ac117563d890e0444b1dd55527f158e696690b925ed087e84787e10fce04fc10f8294a78b063c9e25637a1721cdab1ac3530881560e0cb81daa8f3560ca3c563386425862860c52f218158c629f869aac5f0b140c780371d95532e29d817e89cb008412e84e4855f0b1ca6540f5855e03d2b16c155004e007408e82be8d0f17cc343873cac570b943a0530789a24c1a07ac0f52c53199413152af86424abaa4fc15916b122ce45986f0a30b04548c25413861e527a060c30f0182504aa59c32b296558462e69610ac4f0bf41365625899e506ab11c3010e6d416e1ec8d5085c322b417084a720b5588621484b8ac3f1aec2148470ac3b1aec36292d6842b085414a46638ad2198ab0dd4e90d5258663dc87e529e1585e19083291a1158560f083030ef5584e25f87fcac2319bc399543d8bde50f2a78c25329e11ce61828738ac1f13ec29d9544ac1b042c85b554186525502b05c0c1027957ae189937aa96f0cac0c78329099a4644a5b82b6ab1f57ac6605471a18216dcaee53e7a7ce361460185cf1b514f9e9f385cb28e14f9eac78bfea6930c449f3416784a60c5ca6f9349052d03160b380c4ac130c4433d8740ac0f0c4417c560582fa08320b4c169041954362cc950cac0708242db96018a7617e2affc32d09a657d43108764abfb17842f99446abb31b04aec55fb82ae170c10655f98ae202040eb55f7890e5202afac4d30a2e511c3138764818b031410444f789ee42b233ac6a90ce942461949090abe7097c15b55f1831e0cac84655ef831e0cac85e5577863a55da216c42d0ccd57b6394826105f157ae65e93a5190157a684788ad21dd579e302874cabcb0bf4aeb42e184a60b82af1c3670781578618292f6abbf053c0a881d4abbb13ec31755db82264612aecc49323a50b8639186a905c1575e18e8332abab11f4a9855d38fe622b494247b18f6222da3c1c3370f055746088812eab9f169432d531983aa4c640ed42358c0a08d2ae6c6610db5572e2f886870af9536619694d8a43f43443a085df0be2487aae4c55f0a2d571e2f59270ab8b1a242be4f33831e42da112c2f304491e0e03587831e65570eae18ecaa8ff0cb4a3f55c385e64642ae0c61f26414c660239318a56b1a7495a518586461ad48c29078a1c314dc87055bf841256ce29d95b285570aac11555bd84ba0be2addc20b009a56e629a817cab6f097cadac67d0ec556ce023817ca967423c45694b305e643baad8c7b311321bc2ad7c535041956b6abe84b3226d56ae3fa94dea1df0ca48775435864250d293ec05524f94abe08a84cb05324abc0a155a98a621a6aad3c68d0a2d5696107820b2b47013416655a186860cf4220551baa7a546c684553daa7a36bc3558d98aa7b1aa435a8d948cf30dc42b74675aa7a1fca273c67909ce19d2a24c6232891567e2d281dcab3b04dca32559b8b721032a3ac30d28ea1552accc28900a20a1aacbc13727760a2aacac4cd0652050aac9c30d0d2e15529d8c32927614246199909129d1564630f9244a8bb0c2c084945d088d563e2e98d80ab1b0f243168408ab1707ac058c0b121d956262428d2eab0f0d141f2558586ce538e26794e2ab07044c0878aeeab0303ec09e557f8c0a032411752ffa5fe08baabec351088555ee29b85fa82eb04140ba828a8dbf15ac36f55798ad6076aabbd4bb0ea508963ab8224aaeb07ac8f6557382a6) (ReplayFast.packedGroup 6 0x1314b3292d49ac7120c6b1565d8df61c043818533202f406c8018efd872240525c5c59d0a6614bc2ca859b0e061c046b68b8b010a5afc77e8ffd202e5b1cb2e8d8aad8f0f6480656bf891236a2b55c4c709ba4474a06568987da0e4482d56859ade1b046ad567389661102b2ec0e907e94fce26293f2ac9f01c40d155db90f61b2493b55759e020e64801555f8916137aaa9c10f06423eca879d3510bf21cac879553984a6576aa7bc4c506020c74a4184dca99b0c04a43d40b290750fc4294895912a536a9bbc5eb26994ab619992a9ac9e1fe2774c32f0ebd2d162c786549627137c89595d69623177c95645f18be21a4c2aa491186524a12240c2fd066511fe261848109b50dae03b935e828f0ca40a34271ad8e101a12cc32727e905d60ba809904e21db438587150e2e4ddca2580bb017a02ac05a82c705860c2c09b9487051a0554128825908fe53341b59455005511fe30f92a90c0a5394b73891108fe5a145a28b112abe0bfc19987f30fea423c45690930ea65bac9738b0a88ff5b9ca7b948308fe4bec19488b1116e424c3dd965d028604445e749119dd25ae44888b13162208e459a537782ea09c438b8715058e1c2c3b68655289602ec05a80ab017a4eec9bb96f701b654e2138c0990ee609c4327959284e302643b982710c96564a138c0990ee61b840ba86550e76512caa980ab016a0c2c0728137080e0cfc138828d03ae01fca574271858206fc138822f04025b62a7dc447088a0e9c3e55469858653eaa21c2c328d150b61639442a4c31a44a164f7980ca3de27e5c1b31f951a1e1888686885b00f493040df81be55d2130c26108595946019800c87cf01ac1f35223aae6488a960c30125814cae266932a8fdf0c8c3f750c386fa430aacec075231d21d60358874a1bb12f486e55538caa0c2c16782572b3954e6b7a830b28de52bc14654f7847a090cb28417582ea50ce05d944a82eb554c325959302e92446b3992a482eb554c326809902ea076c48887a726870c2c9a14911aaa619340ba94332d120264075830b026e1dcca7b833f2aa619340ba9433061603ac09b80990ee6076c4578911281153dea9c942304b60a22a08c31928212446326864b0e121bf4144947704ae53da0bac0990ee6554c32689112d7e036c06b83ff07820efc1858709067a49cc0ba96aaad7f244404c87732aa6193407596ef061602acaa696bf067e0daca575673863a0c9c5924911acda02643b995530c3e193407596ef12220cfc8ac9521061602acaa68257295e0dccb398b112dba520a952c4c5254a136ab4dc4672da55a162448b529223554c04c877301d6187c3268605115e0c2c09b80bd2a9a055412b92a92a425ae448895392d0949962679264ace72d5c5ae8b412a02298aaafc31d06320c5c6194b1396ba2d6c5898b5316aa1314b395553ade6557cac9830d067e1cecaa996cf01b6035c072969aad9f0c3439d95530c9e0cfc8fd80eb026e5b3c144856904b64cfab7dc0bd2895557e04c87732abe5be6b3696f7a3f65022b7ac5010a1e1802b79d66d080d27ce4f989f911c255044f25699867e0544b4c56f19e0e0e4c79256b58916120c5fc559789162a0aaafd66d0132557c32787132d69557e203833f01d61954b7887092abe565c05581db00fe5a32b78c655080e0cfc04c96f12d12076c2b687730bb21ceca1356f18caa03ac04c87730e76565a23fcd2108fe34dab77c017002a54e4aaf56ed85ca0ae2488c9151232103c48856eba5f62d44a1a8b80add32acc83c8ad2932f27944cb89f92a022382a4bc301292d5b7611c96dcadcf131426384c315ed5b962588404adc710e414456e186364fe2b6fc87b080d5b765958b352a022c8ab6dd6710b5d5b6619882f8adaf12c425b8408adab133c23956d380fa0de2b68cfd109b95b3e185833f0bca176439d95972aa651dc0ed96cd8ada145ab65c44508861a640278358ad93122c2448d72ad8f50841bc56c5856611c2b61cef707023be2804cfff07064022a36c51703d251b2b42d685088d5996b3288b6a7e74fcc26e54f78caa069430b861129ed4a969528846ad83131496a559985da0b94143417586160054acc817504b6508a488c9112d7a24b2b51c14f2d455afe24b83c0ad7b0c7440856bb896212dc20156b9897a12ec5ba5399899e4e6292dc2f304ae496ab5bc21103b5512e185944aad6b564c3b956b387424b1a081c42702051a1612d8684ad630da42b756af873640d2b56c5ed2b255aaea578286ad53371c0de8e74ad4f1c2414456a59e323e5c0928f6ead47054c10556a1a5ce2a6ab4fc53b0c015a76185969ba8de04f2b4cc56d26a55a5e1949362ad2b122c6a956938a6214d41435691858e1dcab47c2ff1509460e35486b51a650a7e8c1829ea033432c39a4fdf9f0640641498fde963f0c3499e855496232c4458f8b192a0229729fac4c527e95486a90968f03663bb2b47d5211dfd4e1627f9384ad1b0c2ca578289050e053ca374b4596ee2d14aed8b6ca217442c238568b864a3ecab44c14f02a20762b43c2ed051959c60a79670ad0b026c14556838b861952b40ca7d15ea174c57140b9817200aa081c25902054dde28185110c014cb627d93768283131c9968140acff01241ac46858d0a1d8ab3ec533088151461849450acf7243411c890aa95352a48085679a5ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1d404b802b01e2388c0189242ae3b18dc9cf571bacba159475f81f100ba4e7c31e8ea4a20301d488057198e521c9c36c86db08960a447b057178d4e3b62b8ad6cf1d413d867b09016ab931cac394833f2b915c4e1ff8dd4ae230e3c02f91e4ae1f147c1cd9238ae1b1cac25b84b11d1e3a0419f8662ae1700bc0188ddeaaeb1b9caba9688ae0f0e84738488d911a39b4b2e97071cea164c2c79709ad8e39fa446c0d303b6034c6e397091cde0e0c72b81a9111a156cb85488d9cae06a4446970ba46639e2446c1a9111a193473f488d8e561c9c317821311195c263958729029e0cfcb838e750a6a5722b83c0d30ae2076ab82c4391ce55c0e1ef9148ae033a547428eb50aca5972b7fc6e52276373ab7bc4650dc55bd68a18806ad9f3a441c18ddaad8f1c94393876ea7b71ad473e5117a22e373c74a83831d09445e88b8dc9071a3a0288bc37f0732372a069c1cb27b65b1c88b80d32d9e15a4b2e96d3adee3a141c98ea2ad9f5b3c069c0d32da5445eb6393db06f6072c88b96cf2dea39bc1c08e6cadeb011c17582f50a820d6421c843b0512504c0bf56cfad9e39ba88bd11727b60dec25884b500e65bd423a8fb72dfb039cb6b56f7872e0e7474156f5a22e5b1c9ed81cb038206a4039833f008e0bdc25b82f5096a053c07480e7013e00ac07c843b2dba3a3c72c8de71c06152486956dd872639c288bd3db06f6072c0e082f105ea5b7427a82b7222e072c73993db03965b1cb79c39d1ce15bbe3758e7cadd7301c63782391a815b76b6393db03965b4ab6cd6d9070e0e4c74056d99d260e0474156d39cde0e1c73856cf871639cab63c1cf039639d29edc1cb039e4f6c73a56bf896a519a9edc0e70382072c9ed88551cae3f0c70056898dd639ca9edc85d039607040e781a927b639d2b2ec72b0e52053c19e85410a2d571629183d9068d519e29f8440a7b71cac25b84b1029e4f6c19f94f90a82198ca335575887239eaa7cce571cda1534a7c8fbea7b74f6caba8e6f1cda147c0768e70ab47152c2a68e5aaaeb1cac394814f067a150428b856328cf519c73e86eb0b0e53e63228e70a8cf39cc73e843927a239ea9edce6f1cf248cc72b53b39d2e3a1c1c18dd0a227147c28e8e8c883b0f64292911308394da60d9806b03114a260fb9140a3d7018c0d98219031145fe20985cb21b945be28f8381233144ae2ad856703ad41662a68584a0670df41ec852522e200048a450278ab619342d641898a9a0622155c2f305553f16a05912b29bd3bf618e84bd2999358e303881090db1c9ca3347cf821e555489941638a5a058a2ebc27d2b45113e0379280856721a43e7428b85221e020d1c1a320a640cc1c890588347068c2eb904483470d6c1c2878480d3068c03487030df61c0480d837b05163c041c6900b09ea358a145ce7f27b6402c1c29014834701a438186f70df6409c73f870103463c049ed900b05163e2403782b30352073c0e48fbd1fc614ac22780f110da3cf47e287bf10aa450c3c090170522112ca7c486d9cfe4f6c80580e311363d3a227d0271ed2111484a842d084e04843df83a9852221543c042b380de0edc944428b8df61c0c73f806903463c049ed900b05161c0480d86f7204e0edc8af83d50092157422782b30b5a18c404880711fc6405c4078825082e4052159c44f0352073c0e48fbd1fc614ac2ac9017101a205487b92831f8a458479e80e31e9d068e38086fb0e06406c6b180690e061bec0d1900b075213d20d1c6fb0e06017c15981a31fc50ace03487030dee1bec813828b0566169c2d181c31f7a14ac019886d1e7a013c3e5901506b2408c32181f7017e2f820d1c7030df61c0480d81a3102a1d72428c02f1df9068e2ac9283034621447a74b8b80664eca0d1c075250606c40958781241a3da2034c6fb0e06400c380901b0dee409c0348f01245a20243ce8035171642bc7f181a300be016c8058f8909ea169c15941a3810e06a40d150af80ba3bf60d880869ac704a47c441a382520acc7c4406997161c0c37b86fb204e400c294870120360a2c2ae901501d23cf41ed83470ffe200c4049143104a1e246b18efd00d2402c1d8917f0b5901a601d83db271e409480b8fe3056601c40d182271f12084c7a7806923d5405e2ac916e9dfb112c09c900b089e3e24159875d1fc5358e0d481cf1f8a3ef242cc3df00764da442c4b8b8e061bec80187011dfa406a41cd00506fe3fea3c2d04106fe414a2ebc37d20c9056e37d87010e06406c0ad85330e061becaba44f3869e42bc0c6428bacba056e145859d0a5e166c37d815b2b8a2da20adc6fb0e0614d47de86fb0dee1c0c29a853305161e140ad8159051614cc29785190e061bdc37d86e5204e400c81191df100620143ef88810ce613cc2eb83d920291e1628c86e5204e400c7de804109ce1e148ef428b8df61c0c29a852f0a660a2c41c900320463ef42e585cd218d20e614586fb0e021bdc381859b0a5e14cc12490230b96173468a8bcb2ce61cbe06383f2891f123c36486c31ac1123e67086c119d50a2e24786f70e0614d4084828a891f1c0429985950b36123c64e86fb0e06405a247c6fb0e021bdc381859b0a6a165429785330b3a57145c5965d16ca346c81396732036400c811872f2d123ef40ad91d9100a20e46b1848ead0b52ec96a448f8d3a1b94b42848f2ccb) (q (ReplayFast.packedGroup 6 0x48b437691f68fa30e6c28f937f0f43217c867970e8147034c1f58dc5111a226c0d487d11cb63974049d65d0aca399431d84b1067a053c2a0872b096e198c73483a10126397c44283a71cce026c9e883d524562182049c3a12cba159473284b1067a053c2a0872b096e198c73486eb222a217c3d08129025638b470c80f100fa09ec441877f026e024c0f88de3005e028a3e8c05501a60fac6e2888d113607340d4835b00be16241e08e5d0c8a44e22c4ce5d110a399c28e838f00be03b443191bf010e00c421d8e1887d7226c06983eb0b12484c1f580d311361f4442e85891b9601acb7a458987d6034c44d87d110ba21547e18dbf07fe0fac0698dd51bb6034c44683eb03521f4442e88550f36000410d889b0c761624163887f10c21f6442f90cf0e16375c8ec8dc9279e1dfa43fc3eb01a6223444d85892476373c38b8dda8b1306a4069889b0a9a0fac44687d110ba21547e18dbf276e0a4494e914323fe16246e7887f1b96475491dc39d1b99475625a91d52cba11028eac2911b82376417b82f10aca08b46ea93d304360db46254dc18e521c9ca9b487f8e4e01ac1c5920b202e48ec6ec45899136034c1f5888d035215343e8885d10aa3f0c6df93b7253a450c8ea8dd9239237049ee8dcb00d6162443f53dd88ce0ffc9e9c2f705e21c9c1168dd5043631dc35a8c60a76f061c3c0821b2e26372a94ec7d110ba2154069888d07d6226c0d486e523fe375c37386ed1bb2373c8ead1d505220aa48d38dc0a3ab1ca439393d310f2372c94e8dd48fa3034c44683eb113615340d4872b096e12c40a787d11b920cf42a091d50dca21448ff8dd70a3a1b9c2c18dd90cc6484e8a88dcca3ff1ca43929722a3ab0fac069889b035247544288586a3ab0fac069888d113615340d488510b0214746eb88851b9a0e746e748518c8a37323e8c0d307d6226c2a681a90a3e1f446eb88510b0a38e61c98dcc90a306a44288dcf0e521c9c37286e71bb2376c71c83811b9643162b484650db138e60d487250e4e3efc318877090a31bb489d47d187d6226c2a6888d01a606a4394872504fa58c444296fe87d7226c1f587d1071e01748ea47d187d6215442e87d1237e1f34867889b0a9a22340d487290e4a214471c83451daa09f4b18843f0dca1c2c8628ea32e020e8488a50c5825638aa76ad65d0a820cf439584b70962053c1b0851d1c1e3a7475b83a10c8a198c2c386eb1da938e68628e38a3cb3a343768e84a18b1ca4392827d2c621c2cb878e9090a30fac42a885d0fa246fc44d854d111a06a40a78885218a0cf42a0965d10a20d828e6ce9d0dce3a7a428c05d0a3614747078e9d1d920e8442883a70f9637d21b0d1cd07420d828e6c72b096e12c47498eab0cc615947568ea90dce440631d8580a18b223444283eb10aa21743e891bf113606a471cd1131c720e841cd8e829c7315342c18e390c8a3a0a71cc05d24250fae02e889b03520fac1d0838f1c533f0c3cd8e279d523a4c1ff8e069c1f147475548858e521c9413e87112c610fae44d888d03521ca439283eb1c1e09f4b18870b1d2200d44424e0f91360fac7078e2700ba06a444d83eb10ba1e6c7e18e8b1c060ffc8cb8e809c4f226c1f58e0f10be433c88992389c1f444c0d4805d0f36153490782910b06161432286e51d564f447078035215e47343cb4e0f8e521c9c74788791d15221628f87290e4a09f4b1886e523be431482c43eb80ba226c2a6888d039a06a43cd83eb1d521914442827d04f63b3c713851d0062088e2c18223215d221602e879b1f86383c2a0833d0a9a483c148872b096e12c4393814f1c523b443318e9b1e8621446f993dd1d8e4ebc42e9143202e044c71c807511093d0e3ca91bf2286218c80b858708961b9436e4e2980ba1e6c7e18e0f2cba1ca4392869d239215bc71c8079110a37cc42891bf10c64f442c38ecf0dca58c2442c05d27ba025c7638883275e03c44318e27237e47fa1f5c89b1f8659740d4854d00ba483c44687290e4a158c7a191f310a238a488093b727a20fac8f293dd1bd622146fa51e58e521c947538ec9110b1914442963087d71504395872504fa05947648df507d61802880c89b0352223402e91e51e8538a602e88510522384c7568df70c8a021c0188e2904f64f7400793af10ba450c80b844b0226440471d4f43acba158c2b28fc30e521c947028e9f1d2647243228e331e8646fc43193d10b0e3a74372972384fa58c27a1c07500ba21440438de90062025c7a18e1ea76f19049d752438aca3a5a44dc89b111a073439287270ee63b1244dc88d039a39840698dd103520b1c44d8e3724864edc743877f2e365c7e74b83891d494edeb8f8dd0a4870b1c0e680d31ba201740d4872b0e52053c9218e87006a021c3cb8795219e21543cd8ebf276e3a5c19f85650a2e146429d91491d7a0f6475253b7908a04a476187051d61490e3bf971b1d2e21149218ec29137223416282c7039a39840698dd10352226c7438035276e5c84857833f01a6374402e81a90e561ca40a787970f2a433c42a879b1d7e159428b851924715c861ca8ea4ae3f0e6476287171d614ede6e88e871cc23a5c9d993b6a49f48cc75f489b91361dfa921c6ff1d89226e730971b1d2e017444d8def1d4a0e2442887952286493c80b489bae363a5c02a833d029e3a941c4889b1c16) (ReplayFast.packedGroup 6 0xfac36c8e610ac6493a1a3c7271d7a44b4007428b8a9619147e442759cce138c0518727096a46cc41484410f4209d401d83db16be24645bb8349092e12443ff90cf16e62db442a885f0d4e0d1c3d183b901da0a2a3d1c72b0e521c940a785350a2e15742c685f9001d0d1e2718e3b111a0a2e3938ec307d61b741458e6084eb1e8405191b3105212d42208e6709c61ca4392872704ea0ee43d185c307b22d7c5bb8347092e12448678b7316da217c3538e3b1d8a3b0c3b791870ca938ee2a5863f1f7d1e8e051882904ea0ee427187a31d6e14ec75e80ed10be2174867914322691e8e0518e77277637921dcc51f0a523b0213ac0a310520d6c44683b9239609d49dd85291d910ee693f853509c6028c25882f10e4e0bd425a83b90f462dac9eb847b05722d845a191730d6a38ea13ac4e30146472c9dd82751ba5223629a84e301461cac39487250e4e053c1ec8b5f12322ddc24b84910a2e2dcc5b6855d0b1a1a9c3b78ed88f4346cc3d08ea524fe39c213ac05f006a09d23d0d1b31cce1e84753854b014620a4755852909c619042c1885f219e48e491d929d1b991e8605188291d56138c29d91af1d6e37343d0888ca53b03a46f5523b80765c0a8d7c0a30e561c949dd853b0bf237ac8d78ea90c963aba8d7c4e3235e039c70351ff8c9e3aba8fbc5f90c925aea8ecd2331d8d472e29a84e30e561c946de8df1006a17e432491cb1be547561ad96baa36712d42239533110a386a8bdc5a128a945468a1872b0e52245428b856b0eba396289ad1df0002201a88bc7170dc144068808e868db71ca4393856b054e1b6a880d14f0ffe450c880856b0eba3982880c7290e4e1b6436d844b054e405c7304e2d896a111a339c51f0cba1b9c2bf885f219e45ecb8791df068e19cc7168dd29d6f014495b4e858dce3a1475b50c59d8a1b9c76b50a38e2e39d274ace85096a1102742c0a3105254ca348c1b11cd515ce2c8851689c70dec2b986910136138c742838907063a0a742cdcd06fa3722271c57306f61a4404d84e31b963a041ca8e929ccf028c25b83ef27760fb2348c6911cce028c028853502f602fc2b984e31d2a445c73380a306f63a142d887132e293a56348857309c610ec8518dcb1d260e7c74a46919cce14d41bd80a30e4a1c9c34885b10b5e156c74293bb0ee6195a851d0a31b9a0e146e750a387120e347514e85814612dc742927307dd1a46733857309c6028c25a869124fa428c88b469185d60bd425a8691088a1c641444e85896e17bc1f84e679cce15cc271971f1ba1399e27185731c7345446e6838f1d2515ce2b9806d0962138c25b84048ae70dec05192a089c70dec27185750ae505de05182f705d605dc0be853b041d2cbe10d8b2e8aeb028c8d944e389c606fc2ba8e870aef06fc0a78541222a3984051927303625c6a2bac4e307420e8c2ba8e390aee06d4741814f0a82445472e4e398dca38e473386e72aea47fc7554e6789620cfc0a7872b096e15043318eac9c731b9439487271d0a383c8628e8e9c1f1b943738e6d23fe3a3231cc33f0e5612dc258814f1d16150433184391da21b9c7674577829e3a0c2a0965d222a159472e8ea92cba1514880805d10ba21542bb46338b6a18cc2ea457786b638a22bac4e31d06028c93e8e0f04fa5c122b9c4e3037e0dec0518dd11b9249cc93e809b0c7215dc28d851d0ae615d46e98dd70bde1a445c44639829e138c6e48541222a3714b2e85651baa12c419f872b096e198c6ec81bf1ba23734b2e8545014649f4132839d0c72373c21c8dd70dce197433b917b10be06cc2c048838c7606cc031939e89c7138c1c9839b06f6028c8d98dcc89c7028c0df97211ba20dec8d941bf829e14d4ae440d38e521c9c2b496f68147034c05181c3037e47642b6965d09c6220cb908dd091070e6c71c44e39b923a1c1d08e82837f028c27181bf1ce1138e0a780a309c614fc88a888323a9138e73380a3037e070c0d4814f09c644d48ec856d222a597428c91f7247618fc2c1885f219e45bc736523b9d0e38dc01a83d900b64daa915c63f0b06217c867916f1c3a049471851f780fe06a48fb92139cea39b470d863f1f9147de25a844108ce463a8ecc883014647560df8e6ea2df00d48e25135814606fc89a853b1ced44d644180a3037e053c73791158e561ca419f96cc89c7399c44180a3037e070c3958729029e1514b2e84e3222a3a5c75e833f0a76145a88ac0a3038606fc4418e670a8a5974069814f09c6445439587290a8e39dc29d8517067e0efc74d89ed0c963a8288ac6451106028c0e187291d2e3af431e833f0a764e0475f44e38c8639b4271803507b24dba733c0a3037e034c6e34883814606fc06988831b8d38b62e3800524c5226e21d96e29107028c0e18883037e39d2441c0a3110659742b5872b0e52150419e916b071e152c02f81bf035239e473e863b2aea44d2441c38f0a96017c05181bf035239b444d888322dd226e01a920487d71ca439383ea911b14742a5919911073efc37286312e110fae2b586d88147034c0d4888d11360fac6e280a31cb21f4472d8e2d10be433c4414e2d8a3e03b472e488387d6226c0698dc501465c3c72c47d187361f4472f88851cce21fc73487a127a121fe39487270e0a43123e8c33f07361cac25b84b1029e1f4473486630a7614fc7318e670c82))) (q (ReplayFast.packedGroup 6 0x210c1588e21089638d4ace8e069043000c75382750772019475286911d56147c2a584e3014606f40d986411b9a39c472e92590ace3ab494a86e71c6a15fc8f1884282f3028c0bc8e708d2306f46e691231ce101961ad96bb00060d6c032864d1d5d0196395855b096e12c4393869080070ee413a8e6706b6138c051872b096e1ca42588727029e475403285350ab6145c00b926701a2000c348c62f0ae70374202400385ee0bac318864d041e15cc1ec80031c2a089c34880e31bb515ce2b982271cc606c40718dd281a31cac39286490bf101961dc80a300ca0f641ed80d11d7a4eec6f740d1a3aa0ee403283db169901968ea83b91cce0d6c27180a300ca225c0688ebd08be03243218d51077e038c7628def124e24923aec7170ee103467338065112e47541dc835b09c6028c22f822712523b9c3ff8803228620943ae84170c7e398a032d1d50146245c03293bb1bde246c4948ddc80cb245c31891d5077209d427180a316a23af46f780031c16089c73081b101c63742001c52500ca105c86188231042000c43390cf22861e9481980d109da08dc2ea4b51a3aa245c5a6c35b096e12c4202892984ea028c1138929169a06f40718dc4969b06cc13a49298366378a48dc35b096e12c49da4917922e0ee4318891b23aa399c27180a30cb624948e889278dca028417b82eb041e1ca43938ebd1c16149491d81f9044e1ffc5f98e612286405c22586a7230e3b0a492c0a105ee0bac107835b124a3af40fc8bef17b6428c1dd4917877218c48ea84e30c96245c76289258a96147c9d649178a76475413a80a3122e39ac0d88e6b04ea06cc6e886e504ea138c05181b31cea448c75b8ec1218a388c8808ec29237019490c49199c1606cc6ff491786b6245625b84b10f45225e39587252c011716132948e8773399c1ad872b0e4a0ee474385350b8a47dc74445c5a3aa15cc2e183b91d0e14d4051872b05ee1ca4175814f0ab6145c00b817b041e028c1138e5904ea06c40718dc88ae70d6c22fc4b72dc90ee6741827509c6152c1dc8e030d62204c43184e3014606f40d986451cda372472c912300e248548898e8f1c1e15fa1dcc54b1d0609d427180a3037a06cc3228e6d1b9239640369123242a444c7478e0f0afe21748a191471086112c22f8e3084eb138c05182751d06171470e882907723a1c2a591130ae6379c9dd8e890c7e160c42e91430d6222360728e028d6301944034573814209d42e28e1d00a205dc13d8e6c877309d4733872b0e4a14d42b98e89077217e22e2c2751cce1cac39285c51d1214ec2fc91d50c963a422e2c0fb04ea3a0c73384e301461cac39487250e4e053c2e185731d0e152c28d863f0b0621742e2891516ca1954446915122d63a3c3588e58911b12d49ae45c584ea15cc743851b0a96138c741863f0b06217442a80fb06b61ca439383bb077e171427d888d1d1e245c72c97190f02125444b491781f64964909488d84ea15cc743851b0a96138c741863f0b062174733835b014612dc25887250e4e1ac48ea8e590f47089c20245c58ae60d6c1df8047077609d4743851b0a96138c741863f0b0621748a185c31cce028c395872905d61c9439382f502fa17147478e0f108638c48ea86b11cb245ac2b38925124e4a54b53865a8d63450c42a8337029a1e0480b86b10d6a1df45c885c716ed171613a85731d0e146c741872b0e52053c2e285170ad6158c72c85511d1517161ad8573077609d47438e830c7e170c0518729124a196c32a86fd279115ce13a8e6709c6028c39587290e4a053c29a85c5077215cc747855d0a2e24a448c85cb124917161ad872b0e52245428b858d8ab65aea2b9c53504ea3a0c051872b0e52053c2b98643051515ce05184e304ea14d41dc8e830e4e1b943218b8d2a4a1aa43538f611cb10ee61ad8e91068f1934b5d428b851624942b98b88851716842c689270a2d09d6733833709c6028c39587290e4a1c9c0a78275007e0a2c29283470a6a0ee41ec8b5f16ea246448b8b772292145c3ff85450b22156c2ae858d16e62dc431a85c51da21a7c3be43b984ea03ec1dc86afaa66221473843b981f638b21a3c27501f612d49ae828b0a4a09d401f8e67066e138c051872b0e521c94393814f068e0ee475283d916ea246448b8b7722922dc42e285170ffe18d42a288551d7e1df48b585631cc23b0c35787808773152c145827509c619047e4434784ea138c31883470c620a2c2928275007e399c1ad84e301461ca40a78ea507b22d7c48c9149077e200c02387df02f607c491f94231d7d0a2e13a8e6709c61cac392828b1d4e14ec2fc863123fe3a941a3c54b1f910a2e13a80fb2a6609d407d8e6706b6138c051872b096e1ca425884b5029e111c29f828b0f460ee41a38b5f092e2dca1a3c4b1096e0d6c201814f09621ca425b872b0146138c1ad853f0f460ee44428405044e0d1c24b888c868f028c178872705ea0d1c5be8b8f0d3a1ad415b8b4c911b24545b194231fa91e8e248891516be2d8c28b841316ca185c20143b98dca221429f835b01461cac25b872909620bc439382f5068e1a741dc891b17021aa45a382b70f4345ac20143b98d3a1cac39482f10e4e0bd435386ab125a2d4415b8349a2d65aea1a3c53f09c6028c3958725068e4eec2fc86010c6207c41a493931bed0d263948727225a) (q (ReplayFast.packedGroup 6 0x86c59440d3829a06fc19f817b1cce138c394814f006a034c75e853b112e09d496b91150a8a15947308ebf0b8b086c03240d382f600d4040814d037e00142e283c31cce138c05187270a3e44f43ff90cf10aa217c0bb8b7701a6225c35786312cb1034e28f8177029a05ec271860b1cc6153402e9059241e0a4435480d3001d182e0bb814d09c6053c88a853f1d924f44007887f1ced171673384e301462d7c0bbc14d037e0cfc0bd8e670e52053c0de81b11d7a398444b82750ada4b5a0a6c17b01020014733800309c6028c740814d1d2e0efc0bb8e99277637a41ed81bd16bd05de0018e81029a3a5c28f800502f602041df83351cce138c05184b709621c941ec916f1aaa276c5af87ff219e06d442f8e6f1cb605dc3d18e9d1d3616d42a3866b0c1505360bd80031d0200d404080051cce138c051872b0e52053c29a85c51d3214941ec914910061f7c0a681f109de3a6c2ad86910a2e18c44ef88a11d421c4c1de44ef8c6a48fa0a6c0031d0200142e28e9907b205ec01a84e30a4a45243ff8535066a028c3958729029e1e7c93380170a2e053474e827d1cdd05ee0028e670006053c0bd8535037e3a0427785c51d320f64b5d86918e561ca42ad85171416193475045c5800606fc73388970c9e3a82277c00302f606fc0028e670c62190c44b8e9882f7000c0bd84ef1b9515fe25b84b1279513be00280031d023a5c2bf8e9909c6028c2778de90b8a396c7e580e31c091716b5d80a3122913be31f851f10b2473c2778e9b044e38122bfc0031d02147c0028e6709c6028c9dd889704ea37a431881f100760f6c7738803219e21a442f93711c0a13bc1138e9b0a8e15fc737817724b24732277ce5b2b461a420bdc0051cce028c0a7817b09de17146e98dc9277614ec44b86af1b7a445431885470d2237122e2c5c51d291abe19f80051cce028c3958729029e4eec29d8897222a145c31885450aca37cc732869183663f32331c33f0e561ca40a78e891d1614ec2b285168b8b01cc02380a30b8913be0bd833f000a399c27180a30e560bdc39482f1096a053c75e8e871ba24eec29d8def222a145c1ed8e610aca3afc116821b188a0ebc73a8177088105ee271817b09de198c74380e71c1603a48e78dee8cc701cc02380a30cc63a2c2e2814f0e521cac19f85652d7e145a331c047014618cc0a786632d7e4452331c00507b218fc2e1833f1cce028c3958729096a053c33185650a2e14fc2208073096a0ebc94084468ce7571437690cf10be46d2331ce650caa06cc5b8463380e617161d7809089df05ec2e1833f000a399c27180a30e561ca40a78dd11baa372428d863f0aca0f6428b853f1bae0ee42779167236913be6e8854d0a9237146ec807f242a5aa45af8b7116e60f0c37e865a87731b9c3768dd91b9e21fc6e3417b800a05ec6e483d9066a37442a386350c0a170c73384e301460bdc17881870caa31545b88633045a5aa403c921502ee37643398dd682f7001431a86050b86399c27180a309de146c32a85c507b221646a883af0c66038c0bd8ded0a7e0ee46fa463396e2181417b82f10462456462a821d1231171628d86350c0a0bdc17885c501c608c4701915923d639622e2c5c305ee0bac1078de707ba07e45f643b9877257120bdc047014605ec0f8851b000a000c271814f0b8a5c346f38e0f07ba182ca9786328b8b011c051817b03e212c419f814f0e5612dc33185470a3601cc00284e307b218cc435886721f2217c77391c5236a37dc01f86eb1d0a377c1d7928089df001431a85c31d0e0f643028e6709c612d432a8d51075e519c2718e671aa2181405182f1029e4454a178e61217a086c62a414d8a8a156c2ae85611d363a7c72d85b50cba05343be4189836a01740c444e78dda39ea0bbc0a3105205da1dcd0cf0dda217c305427b84f63d720c3c213043645646e24179a2ca42ba032c1b100ba45a485740058006138c051872b05ee12dc39484b105e21c94393814f1cce3a4c741833f037e3a9403280051d4e14ec2fc92d7222a198c2a285651cba08b47568ea90366086c9008b35164e21741b6885516561ad40c340059ce2000c74981bf1d4a05e4755800b1d06147c27180a30772397493b807f23b60a441538e351d5a19742a480051d52089c703864100c215fc42e8863242246fc35b844b08a23edc75183af1b9a00d40de8086800b152432e851f066a16d4305885f219e498c00291de8773000c74981bf1d4a05e4755800b1d0606fc752851f09c60ee442f90cf247637ac32091eb01ca381a1dcc54d0c8215fa0bcc0a310521aba0bbc8852a6501960018e93037e3a9473380651bd609d4753817702f23aaa0bbc1771ce109d639587252d3d05de0058e8307be19a425a8eaf02ee1c5c220417783f22fba032c0031d2606fc7528e831cce138c05193bb009a466c753817b04ca14fc755800b1ce209ec710914f25260194402865d11023ab475784e70dfe172c2e68bee80cb147c8a79293219e13bc8fa400b8dce1bb47568e7110fe3a8a001c2750772000c0328ea50d223aac00584e301464eec29d81bd036637347388e5d008e496475b81771d5a1714710400b80063a9c0328ea510423aa42da827507721a44755851f0a960cdc27181bd036637347388e5d24b23ab432e86e70c16217c42e90cf24c6450c8a7800b06c6) (ReplayFast.packedGroup 6 0x186c20143618cd2111a1afc72727b10d2624189e4868b0cfc19e839f071a40aa15ec549072e147c37582bc851713ec28285fc84fb190c8b084ed0ba909ee038928084eb01641d08086849b017c01987c0844f14842c14223ace2243a0c3c3070b9a12f439b417983ea00e41ee815f221a4dc2069c3db0865028e32a820d17c1015629081b901d900d62db95dd0bf100162b4884e8007001473880550146000c93e8541096a09f401a40938d8a11c202ac0550146000c93e82eb05ea226a02ad1171d5e001600180a300aa12dc2588093000a0ed49d38090800b000cb2e80050ad2158cb5d400582f2034c2b880032cba028c93e84e3096212d48838005030e06fc5be8b6706da11c20dfd6892dde3ae20c3c00301a605e4b2e8187029a15b4b5d418782f2034c00181bf2cb900160bc80d30006597400281bf044600140bc80d3000615040a78187222a05320dfc567029900160698179044e5bbc051800324fa15c48838093000a150419e84e30e52053c5b3822307560d440c381bf2846225a113ce7302f3024c0018541014612d40bc42238c0a5bf404941bf9d32113400741879d363b442268eb4829b06cc72b40d38126000c0518541096a034c1da814d02f3448c01a414d8126000c06983b71ce9034e001809301a6028c02a84b709624f2c04840d380060eac2ba40938006150405180d3029a3adc0bc80930aee000cb2e854509c63a5c70f855b0ac200c474d85c51cb5024e0bc80a3000615040a68eb724fa09f4069965d0a8a49cc0f8833d09c61cac394814f01263a7470f851d006206f4322817706c2396c430916b0fb23a6c1259361024a084c7028e33054a4c02049c14f0006150488a8179029a06f404980032cba159432280a324fa05e40de814d04fa034c002854524e607c41a284e300ba089c04391bf10c63b542c3939f0c7105e6051800324fa053413e80d324e607c4b2e854109c6053c6e58dd7037e44542b28dd11b8a19146ea83b90366061c448414d9b8e034c001965d029a15b4737414d81a600140518e77277639bc001965d0a8a138c2b281791cf2171472b40d386b61cac001833d0e5215041a480032cba034c0a688510c7a37442ad8dd4829b034c00284e30146191431e82231d8e39940a693bb277e0932111c0032cba138c051855b1d7a39849dd93bf1bdd034e27180032cba034c11180050a8a028c13a855b1d7a39849dd81b102f2455a13ac05f000659742a284e304ea398473291711cae203c93f88251c324e3c09583d51cbe0ecc04d4275800a000cb2e8541014649cc271872b0e52053c0d892331d8e3afc9dd855d049a3b4401788750516026c2f78b6484470d6c2c68dd081a7138c06982231b8a37540d99232844715c41ad80032cba15bc00280a309c61c9c02f81bd044609d4043802f049a4eec8ec42758f2a0ea47a1424da46637ca111c0050146398c73293bb2562378a069c00500065974051856301a606f41118e631cd24eec0bc835f1cbe162472b4223800a089c02f84e3044642ba113c0030a82028c01881792776389475b8e768447138c8f9417980061504051802f2e163adc6f240d3800659742b180a324fa138c6e28dd90366371c13e8dd723424f42002c0032cba15142a084e3014612dc258814f0b86001406981791ba218fc28d82231b96100c2b38dc503664a6a111cdd105ee0bc488a85651b8a19546ea822d03662cba0bcc0a3000649cc2e182f705d6083c0bc84b70962038c20241b59bfe37ec1498e1282f3028c0019273075602fc04d40d3800605e4b2e40058b860014001965d01a606fc2b2865481a7000cb2e858d01a505360d88e6481a7000c2a0833d0e52053ca118654800b001404085c3000659740a685770c8616341e080d282f701740d8971c82f306fc2c6414d800a02042e180032cba15c431f80d306d20f02069c0030a82138c05184b7096a026c5b283f12d52175c01aceb70889001600180a3000a49cc2e182f705d6083c1d380e508bd00162e18003014649cc25b96470135000e0a7814d01a6445428c8003037e05ec00284e302f23a1c01a83d92292190c8e14179829a034c05191590426000c0bd80051cce138c392872702f245bc867885f10061f641ec80350c7e06f41268b7716ea161c20e848b1df905e6736800502f606f4001863f029e053406991150a32028c8ac821324ee138c8ed82a71d1e383c2a48891245607c413d40d3800605340df817b000a138c069863f0a3605e472c91eb00ba380c23483ff1d1505e6002800309c605ec0a681bf01a618fc8b790cf10be4ebc0de87d129f1034e7438e61006a14941ec81792291000e0a681bf02f6001427180031d123af401a851f01a6398c0bbc1b50a9a191411140d38006053c394872b029a0cfc0698ec70aca145c29f8ec902f63a2401a81bf1d7a138c051822702ee383402c80870f2e46fc8678863245a4f44759800f246239da069c003029a028c17b82f10c0a034c731936722b1034e0018e89029a06fc75e851f02f6138c9e0400381a605340df833f02f6001473384e301461ca40a793bb0a76225c13a92d7222a159400183db1bde37cc6f1851f2781000e0a7814d0a7644540df817b0006138c74386632e1a3964707805d10dd034e0a68e6701460bdc178814f01a63a24331853b0c0a44540bb822d1cb2)))) (q (q (ReplayFast.packedGroup 6 0xfcc09e80e501d21e7c41087110e1a3d947b18f451ef23d9a410c33f067a068c1de89ea8f3f270c01288f106361e7c4c68803104228f21f9c9c3004a0fcc1b092e90bda252498d843d034627ac1da8243123d1e7e012836110791ce62b886f286c3009440183f30eda1da44e18a3d14920d8439c87f286c30094401836107e6270c3b48a49063a0c4c28785090a02144c19982ff28e602ec2f6952d0aa91ce618e88ad250a21d21b0c3f3004a270c3b48a49063a1db451e8821131900a63939228804b290c00b8029004a007c2199551097e270c1b088eb0602140419e834306661fd484994db0e6e19a42e1879f088e02ec084960486c30d844c6810913860d8452180170052009400f84332aa212fc4c6830111e24d643fa909329b61cdc33485c327da1e7a399c1330f5e1fdc199472f9072402477f436187e6270c39988eb14861cbc180833d06861ce409b83330fea424c1b094da8e731ccc44b8a3d138610bc44d85c30e7219a4ad0847d092628844788917adc20444aaa48eb863623c239cc3f30e66290c39789c3060210bc39c88a511561f743fd92e314863fbc4e1489b8e660c3c4e1820d2162083c4b982f305de0c6447889c302ae1ccc18783f3112e28f42d18a43060210bc19f801f067a04f444d826f04d219a412995a11346125c24982c513d628848c782b50222070441c8f849137290c4e183010fb64202397c341067a1cba44bc9c314860fcc2178341067a225c397c4bf140a17bc39748978cde0c043fe8885a17e22ac16d943e8e6725244788a4313860c041a0833d26b21fd484992e7112e28121f9c3f30e66290c18089c28e67270c401872507e6143c28485010a260bf417f898d28e623c42698a490e6621d62678a208e670fcc1698a372a024fe44d187bb04ee22dca79897287e721d41f989c30b12124c3994875938628dc52188750fea424c97b8a05086702f421943f3938628dc1f9898d110a290c44d88ab0ff621d244dd2f72df62812442c803099e1cce510948b11e10fce51e89c3146e143c28485010a2621d43fa9093110a51cc05d83f31136290a1f9c341067a19bc97b8733140a170c1f9489b900623c418d8820910b28dc4e18a3d10ea1fd4849850f0a020d0419e81f12c22290c401888525d217f444bc0bd07dd2216269877690eb4d6447848238c3a08c2271d09d26b110be07d842f0ae20cf41a1886b088e208c24b87110e12138c4f5482381f6270c4118a4306020d0c19e84470cd21404289869b0616512c43780bb140a23c44a48851a6b24274975482381f60d0c19e8447138610bc2b88501067e005c3448313104604f405d80e9129205fc1df89eb10720b44165823903ae063c4b9442f802e007c2178875012203ec435849706860cf422385010a2603a4428813d06261a6a43ac42f01f6143c28083410a260cf41a1808f13d6068c43a844701d204f41f78313061e1a6c50286010f3e1c44386901c90eb10bc07d830b01d204f2437c0bd027910be07d886b110a03ec1a1833d088e21ac217887510de126243ac0fb06860cf4223866910d611f42498a3d10ea208ca25889b148521d64358493147a0d0c19e84470cd211f42808513131a1a6c40184d11386590c17e8333251e1bca217c0fb0a02144c19e83430256049443a84470cd222144f5842f0e1a28f424c889714861a6ca25889b817a02ec502894920424baa44bc34108c71c9490e442f867e0d0419e93b3201210bc9d484631f1a0e0c7c9488581f60d0c19e844709222884428898d138623c4440c2fd291521d607d886a901f0c74407486f8e1a1c4477f486b867a0d0c2214859862604f2428c4910d2e288452189c311e2213e180948a9087095c196953a90735b0c1c7839b1ff1208e19e83430d2e111a410c4cf09a62884524880f85fa574caeb480584a61aac95748038e4a42923e8c30129bd1f0618c83328f3f290c2e989488f2b277c20989ec8d5f15ecb264691863a4fd2335ce9106fa3aba1dbc4c1098a131c26183b68cc70cb4a34463fa23a135a31cc341067a4c3a31ac1cf02f917560018e4d1d7a3b1c9638df08adf15bc50585d3129915be2e585cd127d13b61778208868b0f541a741a38ade0d141bd833f067a068c2768639070a175431a88388c7313b40d1856f068a0dec19f833d0baa3fe431ac5090a0218d2276c56f068a0dec00f801706fe0e4427680908c6b074438a85ae8baf149c94441a3867e0cf40d145d5867e0cf42ea902f073a40aa2eac38b070a40da2b7c33d0ade175c1a285d503a23ff41be900c8c1707dc9e3456f867e0cf481685d7068a41241c9856e8baf0d141bd801f002e02422eac5d5206a0e0482e45d5870e0df482145c5821e044c47545898d1256821a2c3450b11058e02081628b1b0374b174589867e0cf42c48f071e220df478c4589867e0cf42c48389072a40b22c4c33f067a40d41c1904889c70cfc19e84e28aef131c19096d08aeb16841dd44ed868a0cfc19e902b072e412c0e89004868b0d1419f833d09d915be82a81d1200d14fe1cd951889db13b478183851e0913b61c8837f1e1d0d161cc834489c7402c8018381203d11a642484de88670d0419e83ee883b039c1de43b3877a0ecc1dd43b7867e0d0c475939d12110ed619f833d26b50ece04785aa8753122c2418a2a874f27e49d888e086d3) (q (ReplayFast.packedGroup 6 0x39fc4818ddb24b239ac0d7852109ea38f443f8ebb0dca1bb46e08ed70522469c09387cd1c56433c21f92491d21240e27a8e3d1cfe21fc0948eba91d710fc715401f80061ca4175872505ea007cad448e78e521c9ca8148dba4d2208244ec01702a21cac394838b06fe3b1474885610a66145a410c0e91bf1200e1c28eae86c7158c394872710f21b8c2258363071601a4762475d887638aa2c4c1a9000639540db81ab1bb609ec7354435886a43c2289c371248d10ce17982e9050910760dc81f5273502e639287270eb902be00b80af01710ece00b80b511390d2600b853b27010cfe00991a8867b34946c38ca71aee203c6c141a3802e46dca24402985fa2c4a012ce3d08a63b6200bc0250692200c01484cf002e068c20e858913e5005e01283491006133c01484330626005c19f84070192039c072813d087a4c6c2aa833d0eda193c4938498867b11f4012877712aa1c4c28984df21ce0cf21a4c029076611f40d1841d11d60d221d9c3b311ce10cc06480dd1042136c4238853211e1fec4a688db1212240c4b9c3012bad23ae00b9398874f1c4c3b9433d867e0cf41df88eb074d25ae9978963843a4a924afc5a10ca9255624b8588929b4ec40a2832512f52526194893fa7f2120c99b492d908e137a14fc253053d24a6245825891fb131496648f7864e358a473c017067e101a470c0bb041123262d18658917f043c2bb463f8c7e411a435c6690de51e5619493f88f0b3ee40dc81ab1fc118e606e822e8c170324b4b45138a261e522bac0dd080d107600b833f080e0cf420e450f83ee3b32280c78b0e6d100600181f700190ede17b8400876b0e1c1d08f02875342e49734017802e00921b4c1b7035606e477943439f5e06c477243418626072e3b6937a802f072c00b84330c0a0d0441096bd10220ca446d434186860d0431c836908fa122c2ba89cc86d3072c00b84c50a1e135a1a0c3430396005c21983690c0a131418e8753116e207c26f847d0916162430541cb802e10cc30281cb0682277c47381a325f60ca423e88b7254a1eec1db84cf12510d061a181cb0c3e005c2628605067e12ec20788e123ae4bec95288b708fa1eec0a281430192042ca7183488397005c21983430c0a187c0e588e7119212ec19392a508fa45ec24588fc8397005c26284330686181419f834125f60ca445b87bb028a032420284cf03964a9425d8928839711f48bd83a8803f10f4142401786860da44ec834306d210cc50d833f067a1404326864b003e27e400b81a3081e23ac23e84df01d2214c3fd83b5041a072c8078ffb070240121dac95505fe4d64484401f86860da41da4017803e005c4fc840f012223aa280c34306d210cc50d8501081e27e41dac61f076a25ec11e892c8a030d0c30f833f20a60cf4820834306d210cc50d84bb12f608f449683b513f224243c2850107064cbc791821903923fb2287c3430c0a211c456850e8c17283c4e6860b14ad1c367eb81b31f69182e25d96bc8ae703248b1456fac6e4bea287c753063a0c9c30f895e8a13465c3df860a868700a421983428803000c105434388021424287862f068611f4302833f0682037420284c1099e15cc2b745c586524a922b7c0251042136c43588470d3a22b43a68a4f13b2296c2b789088ae710043ba4501867e0cf48209053070241aa200c5090a1e18bc1a18573099e100428080250a260dec23e84df10961ebc2e288eb0e1a1c4c98d45c588fa007c00b808101d20244189813d26f603ec37e812d0b1a1712289c415081e282a280c57308020dec26784990685100628785090ae6100426784c10c5e0d0c30280250a26143c28087770e120c4c2aa85fd017603ac24b801f002e27e447089972be20242289c47d2bd6142428986d910d612ec50d88e7141e55044ff486b867e136c423908f115a21ac5278a1b117e104c829486ba54a4bec43548bf949e276450d890914661384209845320ed15ce284850f0c5e0d0419f857290d70c7446d43b7a14a1c9441043b3898a131c4844343876e1424280833f067a0ecc302802503462384263886b108e22b41a192fb064a258a435c1a313da00941a0833d282e277c1f7813710d50ef624584da868722b48478025067e0d041a184c70286051497d810b01925b5420284d327f228ca1dbc1a30c0a0cfc19e8029076e293c4fc89d90776169c124892c876f22fc01283b703460cfc1a192fb065222dc3dd881f0286042cb6a83bd27f227921dec33f065200941db83430286042cb6a83bd138e5b8451343bd867a0cfc1de8025076e505c49f8341067a03a41f748bf83460cfc19e88f711c2236c1dd85a7049222fa49fc025098a0cfc1a188e70652050c08596d512534fe44ff4927867e0cf41df492586024bda48fc2fd29bd246e162930c91ab12f4aa945c58b8a267408888d492331d9ca3f456f897a131c3c5850f0a021cb42fc84bd06021cdc97b82410ade25ac217c30f085d23ae19f833d11d64c8c1c088f1871e3c12475c33f067a40ac29f904a9137120c0888fb290470cbc41148978132526a43ac76929d518e625e84bb13a618e44dc4575867e0cf40d18575136120e687a8848904312f425d8a1486d30cfc1a084d306d11e7e423955e8e7b44cc873955e885f02ec85843f38bda4d321b0c3110bda1cf2012c02506c24c6c189842f067e) (ReplayFast.packedGroup 6 0xd8e4018eba831703440438ea10cd6000c0c58e54856301ac76280871d420a7673f81bb83a204866ed83891d5d0096068806b1d8a021c7508e7f0006395422580251cd6056c76c844d0d6a048475d878103a21f34b6790f7031710e421d8ed7085a38aa0adc7290e4e157436c412180d63b140438ea101a239fc2268ebb1d5e5aec1be855b26e63a42012c44b08d60fac01240d180d63b140438ea11cfe1c9c068844b035e048473581c707d62dacb8b8b668243005c73f80871d4201ac76280d1035e1cac394872702423b4c2ad815b0a2e062c4fb41af8e061c6476c844d1d75062e22587290e4e1b64b8b89ee82b7000c72a85330a5e3a442848ecc8243021c30296ba81a3021cb5d8017024201ac76280871d4239fc0018e550e561ca425884b50ab6034448991b90a2e3b5c28c85331d224a7c7158fc7101a405c735846b04f611ec0ad86da81a3000c0688e54824301ac76280871d4239fc0018e5516c203460e381d11cd6376c80b8033102a1e74857406b810e3a840018e550a420a7475d838b00d63b6422686eb01a2033a035ce7f0006395403581af037639ac92c8dda80d701ac76980871d420a7475d8e7f02421b6c73580871d4201ac76980031caa14841c741218716152c0018e550a421b9437c85851dae217c42e90f7228610b488782b11c5638f470a80f1055201d41f381211cd6112c92c93831bb501ae0438ea1053a3aec1c5854b1cfe000c72a872909621c9c25a806b1cd6159c0c58873054e496437c86e31bb63b5c22581bb2706478c42d418b802e1cac0438ea1053a3aec0358e6b0ace05441c58571096212d476c8471089a1bac6ae95a70e3501ae1c580031caa14840d7806b03163b649bf91e32415062e03580031caa06bc1c5854b0a42158cb8c86e520b2062c42e829122860d8a14ec0871d4215a414e445184362e8214ece7f053a1c1436d8e6b01a2000c72a8521010e3a84b8c85631da60e3e2a88eae853b021c75084511bb60e3c0018e5500663b64068854b0a4215c419b814b0e4a1c9c14e8e6b2e22466411390c50d4618c4148850f0f023d8476687cd25061a9c35090f709f235d42e488408d47021c750838f00063954019854b0a421c9c41088130d561a8c9c191452281204e7b086a719d51a8e0f88571218a1b941c780031caa00cc2a58521066e052c39286ab0d464e0c406881321ee498c43181610b92089c1328ecd0c624382410c7250e4e35d43548ce88a1f000c72a872b0e4a55ec0f88439250e3a4214ec0871d42005c1c7854b0006395429085710e52143c8cc8227218a18ec3208ed3053a3b32287c38f0006395402f80332409114676c80d11cfe114428781c5054a46ac8de450f810e3a847358e7f01a22114410806f00063954290857108723b5c86293d107ce217c07890f70a1e38aa422c0870ad23a82228ced9010e3a8425884b51c7a11ec22984511cd621142b4c3871d5d11460438ea11cfe07140388b6101220e040248e9081a3000c0dc8e54810f000c72a808701a206e476240d1810e16240d48e7f096a157c8dc8447096a4dcc22240879cfe114475d808701a23b142af885708764dcc71e8e2b03a204946ed40d1810e114475d85691db239fc0018e550ae214842a480d11c56143c87b885f1d5e10e486286450b01143e0018e55007a1ca43928161085a099476b871123250346043845108763aea043c8eb1bb6143c0018e551d2214b402084511d76240c76288571c7a016c04393b90f2e07dc8678ecd22920f542288ebb1cfe1c642af872b0e4a14bc2d4929901a218043188e6b1da607c49cf490391d6376c757850f00063954748852d0082114475d85691db215240bb86451f7e39ac431887b237e119c043805b1c7923ae28788219d223abc0018e5501a62082287ce910a1e3b141c98eae91b7086c20e450f9d22143c6ed83951d5d143e2af84511d7639fc25a807303a24a048dd844688a315a476c84b105e20bd425a847d0a1e3a4446d8e3d08ea114443d8e6b057e0a4c670839707323b1409c8dda91b7143c74888db07223aba46dc01700fa15a476c850f11d63b142af872b0e52240c46d8516920711f425a8531088123ae0018e551d2215243758397252244ea287c50f0abe3b1448185690a1e15b42af88eb00fa000c72a8ec50a4239ac76c937f12aa217c42e8ddb21ee21544a648eb9db23b143758e6b08fa12c417882f5096a38f423a82bf08a20a4c67e812711d61c6a287c47d0ad23b640018e55096212d44848ec50a4224749bf885d10aa143c71e8475239221ec735450f8ad23b644848ec500063954290891d26fe217442a885f21ee01f44a68ddb006621044aa8e6b02a2445429c850e92ab000c72a8ed91d8a14849bf885d10aa152402e812b241e4834715494d9cfe000c72a846f1cd63f0c9348e1501c637e248ec90912063b12484c01708fa15a473f872b0e5212c425a853322ea145c1bc847511b6242492f81d11d5e0e7c6ed4909804e046c16284891239236e0138e7f1226279c24589ef058a046a2b4ce7f10fe15a427a8ebb1c7a236c76280691212253492f49099d7639fc484894d83a204a46ed4909896a2422493d25f121346e422048db9cfe21fc75d88db12070e7475748db9cfe240c6ed92591cd6000c72a81af0a42242482c885f21ee236a484c0031caa))) (q (ReplayFast.packedGroup 6 0xe3e039857e857b0e4c00182bd1c9e06e407483e6857b1914001838f07d606a40d98e3f04f6496470b8e53057a106e88b8e4887d7151c1c98645096a0fac88b844087d7000c39487250e1614dc34d827f1f92385a1c7c547072619140dc955c849f0094007814b0726147c322800305ee12dc1758725071e0fbc10485ff0c96093c0de83e70a8e48047e6885f1f8e37821f3c0031c9e034c6f9424f9baa000c6e181b9049d0e3e00780250e4a1c9c3ba864b071d0f7e16290ea871f12dc25893c2849f147c0ddc1212401052e32280031c8614840a581f51bce06ec72c824f1b920e061d0803302ed093e72c80031c86148412791eb01c6380a127d6d301c602e432596d68377000c721814b03ea379c0dd80e91b9106ee0a880031c8606e432282a31d02445429b80031c8600cc1d0911723ca161c43191bf04ea22320a5c0170006390c29081b90c8a1ca43928727029606ec6e483a1006605dc15188411cb23a043e190f702a215b488a87d9104a217c96b8537049e161c6b68d6f08363a343768efc83770bdc17580030296082432281bb1d160d1c72c80e31106380a1a3c01700860bd425a8151038a09ec03891bd01f24b2a0ddc01705ee0bac0018209008612d432582b10376159c0e2929504f601c4056911e85631c9439380bf006906ee72c80031c86148417b82f1042608ac1ff8e812db24da20a5c0031c8606e4322814b1b920d1c17b82f117c22c5432581c51d163964116821b1731052e0018e43074200cc5f088410c9643dc745885f0a8e089a007c06b004a000c17b84b705d61c94393820b07da003c7418e431d0e3a24322814b0a4e07dc0dc82b10a861c2c1c08be517ce2f6c49c8b1517c6171c1ee8de70376075c6e486db00663a3c42085490d3e4dd20ddc1c503750e061a38e8685633a1c1588347a22e5b4a158c0171d0e000c72181b91d1207dc2938e830c8a12dc1f682f705d6082c395872917b62f8449b8b1507ba195428b912b1bce45ac0ddc0e31cb247ac701400f896e0fb403580250006003c29281bb0a860ac41a38641070200347558401008206e40d788412db243dc00595468703005c1a3864100061cac39483d9072635440d789dd0caa394428b86730ac6392472987170dce354a1a3c01700060bdc175820b0e561ca47258ea503ee0f643218bdb17da24ec1be86552486145a158c017096e0fb400182f705d6082c39587290a8a145c1588e4b1d4a07dc1ec893a856305442a4854d068e39741ec89dc83770094035800f096e0fb400182f705d6082c38582b1037615242a6834706c60f645ed81f71ca61b6c71f43639d5a1b6c72e434787265b64b69887f1d590ac6012800305ee0bac105806b1c963a940fb83d917b60a761c891171d6106ee29284b707da000c17b82eb041619040dd838107265b641cd800d0802373402081b9108201cc3df87c310aa1f7c14e83df1bd6038c0218e07012245840e28e5c853b100458b923f038a389c8b08e5c837719042928003035e00341ec8bdb03f237840dd81bd01d2370a0ddd1670b0506be3208525008207dc236400f80063a9c7268ebd0c8a14b40dc839303761c2c0d785490a9a003c36d8e628377005c75e80030e561ca42a181bb0a8a153428b81511cc506ee001955d1c9906be7df81219f8e217a035c0250e2a01ac0e385b102420dac25b84b125c1062e0fc8de08243009403581c70e2a16c432696d680d7009439582f705e21c9c090806b0abe0ffc326822b0c5d01ae2af8715096a445c493911700060bdc17582f10e4a1c9c0e8806b045a082c0c58dd51d6a3aa47638087073e190c49b81af17c1062e00181bb0316392472f8dcf02f63aca0ddc003001a397475381f7043618dc0dd418b800618f40c58dc51b86374c10d81f703772e8449781ae831706a4001839f0316398c726821b0aa601748b48b8a831718f425b81bb2b9214cc2cc83ed20b6062a0ddc003126e25840fb821b1c7d06be2cc95c88317000c72c8e891b92390c745817b83ee05ea090c0250e2a1c9439396bb0c9a1dc2068c3470b61021e0018e4f03ee3b1a035c7150c9e1dc2012c06b1d8a39fc04380250b1206a40018e55096a06ac73585612372111a043c025035201ac7628e7f0006395404393730ac206ac7354087802e021c750806b1d8a00940d48e7f0a66454c76c85891c56000c72a872b0e5212c425a8ebb08e2113406889e10a2e158473581ad1bb601248de81271c79034675d808710063a82012c06b1d8a021c7508e7f096212d406880250e061c640d784711d760ac41c6837f1bb63a440e880492379009606880871d4200941b18e7f010e3a840358ec501a206ec0358ec51cfe021c75080d10cd614cc2588727096a454c76c81211c7a11ec2298b80804b03440358ec5010e3a8473f84b1096a00942ae88e702b60aa4239818b071d009606880871d4212c425a802508e211ec0c5866b02434974090418b810e3a84068806b053a3b12012ced9004a03440358ec5010e3a8473f818b1c7a0ac475d83e703a2376cb6781250eb90f9e73f80871d4201ac76280d1004a3b640c582b11d760bc417a8b7d0d522d1c15f8561071f4dcc33542b19c7a3b6417882f5071a22746ed8e6b057e07441498b4683170094068806b1d8a021c7508e7f08d639ac1588b7d0d521e043e690f70316) (q (ReplayFast.packedGroup 6 0x13e0e2804f00b339741ce91171cbd013e00581c5035200d439582f705e21c9c17a804f04565b5c2b28fb70c5e18c402c805b0432381c1ce8e090e2e21fc21c84671c26384415f81b50dce2f1a02dc0170e561ca449785170a7a016c7038e11073a382438b887f17461b9c709405ba51a3f0a02cc04303ee0e7488b8eb280ab12dc25884b5043243fa027c2f705e20ffc32a822d01c6013c32286411d4d013e25b83f101462fb45d0821b1d8e3aa41ee8df28017012401a8003096e12c425a800d1242392c726851b009e4364039800b073a392438b887f087202447298e51035207142a486e71c7e160442e885522c237f41ff80dd0caa5baa005c4b5096e000c2588e4b009e43640398e4d0a36003449082f705e202440e28e3f23d637f41ff800b0caa021c116821b1891013e001804f035206cc9518e3e809f000c00683871c9a146c076885d22861ac46fe800b005f038c051400b8006393400684b701c60fc46f083dd17b50006007803500d60094001800b005e013c000800d1242392c7268dc31c8a06f402f83fd005a44e2000c0030e4e016471c81b917ce2c540eb805510be217487b91431082000401988071b9501560dc80551d4e3a4c320854b044d01560dc864500aa161c11386e50d4a1b6c74f40599d4a3af46e88e970a4e06dc1c4824c809f00d439587250a7217ec32596ba805f00d4001872b0e4a00bc29c87cb0bf618c4325804f001a392c6e18e451bc2393c0de92b0809f07d46f78dbd054637a2017c0030086016c0178e4d1d7a3a6432282a2805f016c051804f000607dc3218e4b1c8a06f402f91388017003c0358025000600bc005805b00b2392c0fb8ebc80b7000c6e181f71ba50166012806b001e00bc00580430c8a016400181bd0742016c7268521006607cc0bb8e63017203941d08b651cc6000c72680330a42009439582f70e4e5b5c706952b04ea445c7658797237e346c7598ce521ee218c9bf816702c102e62b6887b00fe12c425a818b0ca9016e02183a1037a1914001851b03ee016c0eb8e3f16ca47ac32a83ff1bf9016e02180030e4a054403f856d222a14f4728805b0dca1b9c36d8e5280b7161c4308825082e174c6b68b691ae206941ef404388023a9a005c02f06b6000c0a5805b001a3a9c6e681b90a4200cc32088410f7e43dc42a885f008639740a891150a7a3aac00585810a92093a02dc14b006a00bc0dd864500b60ffc32a8be1073a02e46e7405b8296000c01a802f0376370c0dc827b0ada01fc02d427b9b7e000c17b82f103ae08ac9d08dc480b7005cb6b872b0e5245ac29e8dd70772016c0018dc30372191410981a51122301c1ce87171b9d06ee3228003096212d41d081bd162a2f840eb865500fe21ec2b6818b8c3e43ac88b82a7054a11d20a5c059005e000c7258ea51d7a37443218527036e00cc8a087bf0f8621543ef87d90496084c0c583d5247e3afc1ff85651c1609f40a5418b809e0d6427d818b01ca382a0c5c2130432052e730807f00b7456487582c50dc101660178035096e0fc405180591d4a3af46f7864307ba2fb49b6865480b300bc05184b707e200d40018059029606e402d8dd31b7a0f740c58b17127614f488a81d680b719141d0805a8317191405184b707e2000c02d83a1073a374c6eb8dcf07ba0ee438b8bee8297000c7268dc31bc20f741d08bda8147000c051818b1c99028e0fb81f51be1016e9b680a280b30d6c001800d1d4e37346f5852703721904934841d0f7e43dc109885510be010c72e815100fe15b48ac90eb222a0b1429e83631d5615247d8404380ba38a2017c03500061cac39487250a721f2c2fd86010c62192cb4c81d7008600bc0068deb1d52236c72e402f85ee0bc41168059036600ba02cc0031b8a38fc73296b31bc500be001854d00b2016c6e18e4f1bc20e8410d802f00c9016e29081f5070236f202ccb15161a0e8410d8dd48087000c7258dd11bde3afc730836903ea456a01ac00305ee0bac10487cb076d003e0358003006a392c7528e870a5a003c0f880431ba20e540db93b9049a015c02c805b00ba3a5c7058e371cc20a942b6938880870bdc175800301d20822007c06b006a3a1c7528025053a01ac01a8025001e445c0018e4b036e37440d481ab1cc209eca99400f80d600d474380031c9614b4020800f004a1cac3948725096a445c021860107aa4acc404878902c20994220870b0d35010e25a9350806b003c012800302960034741852d037200d475481bb000600340dc80351d52010c31d85471d065b641cd8dcd056249a46f580e32dad0ac6001800d0a5a010439587250f8e43dc87c885f0b02002c7558537068a1802021c63b000600340dc8e8300820bdc17581f1041221043e190f70fb2217c900839b1b9a0d1c72e821b049500d67418003001a1cac39287270c96010c6e6839b006a07c42ff94712af60f541098eab25661ffc867885510be48f49e8824f9d5a1bfc1b140358736192c001800d00821cac3928727218e21041ea87bf0f8e43dc01a85f910aa43e442f82130a6e48f4755922d27a23a8c38b83628087010c00182f7096e0bac39282b08297003c012800305ee12dc17587250296093c15e864b00860ac61f7938a80870bdc25882f1096a010c15880e308be08ac43d81c524b211bc319847485631c9439382b128e1) (ReplayFast.packedGroup 6 0x21ec258847501e200ac09b82f725b5007e0078001009e002c0a880cf222a14f404f80d1008613d40a891150a72007c076885f21ee38bc0948e771b8e057c03540ed8b0e190473b40cf8002007c00b800f0a42000400580d300861ca43958151009e03b429e85170ad6034473e8e6f089a033a076c017001e1484000800b01a60344027804302a206042b880030e561ca417584b10e4e0bd425a828701da14e428b85450ad61614238871f10ba35745b38d73193e450c26481971cde443c673844d06460a7a076c0011cee000400785210016034c02180ed1cde00e48cc885f21ee057c09b8de481db000c17a82eb00020a1c02181f7076e2eb2068c0011ce5013e021800b001e0004027801f1cda034c73781b901a1034e39484b10e4e12d43728873037d034629081212331013e00080031c82002c021800f000239b40dc804f037239c4069806b81d23792027c571000612dc25881dd22b239c432292e116c9002e0078001009e002c73983a31b8d002e0078001009e01ac00580031c82371c72b803302ee39c2035c001001e05342b88003009e07640358b670e4a2da401282f105ea19a437a82b716862d8c5a984bd01530c04a2094da80d7003c0008003009e1c9c392802505d60bd437281bf013e029c0358770814f10fc1429194813f139c739406b8c6206fc0018e731c82371c72b8e6d0a4206242a6805d279a06bc1098e79277a39da027c0010006003c2b881d5096e12c425a804f089e03a4864404f8002000c007857103aa053417887250e4e0bd415a804316862da45b5804f16c62d4c34e96c1060222e402cc7fb29bd010e0008043001d013e3938b6b05e20bd415a8b43096212d423a93db16c1010eb798e72803f000c720400f801e000401280030e560bdc25b872905d61c9400f809f009e016438996c70c9e082c02d806b1b8e010c01c843b07da39c405380a9072a39b2054c72516ce2da458a866f03ee3b22053c0031c8639341ca83d916bd010e00182f705d6082c59b8b0f00860e541c480a703ee390c92f8e44814f3a2492f8e9880b7005cb38950c80b31c9439480250002027c02784b500b659f402c406b814e371a02cc7290e56016400182f705d60bc481380a902a2142cab985ad0c9e082c068806b014e370a068d67b044502a6394872b00b2409cae496ba814f000c0db8e4080b3005cb38805880b71c9439480250002027c02784b52cfa005c001872b0e52016a04fc01700061cac39482eb05ea0a1cb49870700b7016cae485170ac2027c0e985b0813f163c068405b8a165b6a027c7072b5100e60018e411cf6099c70d401f802e003c012872b0e5212d400f8039009e05442b081c90a2e113c2998442809f0094000801f00720bdc175800301d2082439584b70e520bc439282f5096a016c15b86fb013e193489785b10a065a4c027409f804a007c000805b05ea0bc415b84f52d75016e25b84b10e4a1c9c02d876f0c9a4de202dc7250e4e46ac03780910b461dd201cc7250e4e0e9a00fc025000203a425b84b105e20bd425a805b0e263d1cb63801f0c9a193c1f8915f088e027c15a803908f6157c03980e704e1027e03881c92501016e0008025096e12c417882f5096a016c37d803902b60ad423981c922b24b842d8405b81ce016a035c1ab1cad016e25884b508ea04e422f404f802e013c02cc59323c1013e00b95a9088214cc8af85170b1e17ec1f840398df6239a007c0011ce9002e00185210a3a3942004d6550fe9000603580250e561c9400780350002012400585390f96391c2fd83d50c62192c02d804f00060bdc25b82eb09620bc417a84b5045a00246f78de11bc637ac6f9809f04360e749fd871710fe10e421d8df7051a37d46ef86e704ce307a004c00301da00240068e4b073a106a004c14b007207d402c8e6104364e7c1258009014e1f5a02cc05924d21f0c43487bf10aa07d401c879b001202a2076c0031d7e3aa47278e65037214841ce838724d2153475a8e9b21ee21fc21c885f1da23ec4767409f9bde37ac1c38de880b7002c012872b001e00d439285390bf6192c000805b00e65aea02dc01700d6003c00587cb004a1cac01a87250a7217ec32580010092013c02d82f705e208b425b84b1096a039c04f80ed12c200ac08090c881db087402a8dfe80b7000c75f8ea91c9e37cc732926921fa13aa027c1c52545002e00780010092062c00581c50121002e027802500d6003c000800b006a0bdc178872700b6084c116822b0c0a03241ff81b3008607dc75e8e991cc61484322936880b701ac012800f0002002c0a5804f006a1cac39381b503765b5c02d86050aca1484317863101da07dc70691eb1cc503b6290814b0e4e2f9c53c92fb116e1eec9d880ed23d6398c0bc80e91bc506ee25b872507fe038c32a83f1014617545f08bdb0b962f920dac04f001e000401a84b709621c9c20184050c0a032407180a303672f9c8b18a7883170e3c000414b837206ac73040ed9d4a3a9c72e85210c8247aa027c001096e12c49d3802500d6003c02780008173381c1c38e04810f398472d83871cb9013e027805f896e12c49ca404f80920244005803505ee0bc40d481c5009e3a9475e8e6103ee190c02d83ff0caa3afc116845080b73a9475e86430a4e07dc7308e0b0432018c12587d70faa43dc3d292572281)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x234496a88c50d3a0cacb1644e786360c7448244d98226426a25bc2c50b4e1c7a25ac689212911ce23884730d3a042c95d44b191561fec240447589a25762237c725062642ca236c50b02a214540aa82b505760cb436c446b8daa069a233c6bf0d7201b49a6445f8bb2117c3a184af21a20ba42e0445f85ca4342229c0ed2221114636883de889f18743b2444d831e4412221c4c722fd02e611880b9045510b626783670c05045608a86ab0642426a20ed3ab0285106e0f68b10882f105c20d8cd7083a30b418c8d0309021fe440f87f3211e0bf455e84c72916050c67d810b085a133c23e84890886492a21cc7f3090110766818abd098e335c18d841d19060bf49ac87f3211e050c08587f9103e0374a458cfb087211f424494e308870d9c67244399a062af4263842d89b612f425d8d0d2a7e33c220ec4172895106ea258c82882f105c68184bb017a33c220bcd03157a131c66b831b01762f141218b4b017a03a4678889b19f6105c26e84db081e11f42458ce51a16169caf1441799ae0bfc55e84018636520a010c48309b5006e010801b05790ff636886cb0055030e189810701850fae1b396d48693079486f822b21620d2410443e78846468a1efc4d10e910ee618d83abaaaa050a1d3c66f112906b63138621005500ce01981ad00ba426490741ff83fe081417c438f915e468a04bc1b10f35012e04b804b00210e0634b95572b250de618896090d0e43442f0802a86d3158c86885b700710d8e2db856500550d1e1fa877f00190d162d0871a85eb4dec9a682e705ca44843af861500d90bc62638fd109b1005e26983cf0c421022008c01700210af600b968c8563005ca2842a7802e51b2151c017163d0a7e00b94ae853b005cb4e427d802e51aa13dc0172cd109d600b963e849f005ca37424d802e5912125c0172b4d08d600b95fc844f005cafa4223802e58720f9c0172bfd076600b921e837f005cab041bd802e18920ddc017289106d600b95268367005ca1341af802e489a0cfc0172845062e00b93e48313005ca944177802e46b20afc01725bd056e00b886c829b005c8fe414b802e51ea090c017285103b600b944681a7005c96c40d1802e488a067c01709d102e600b9380814f005c9ef40a3802e4b5a04fc017283d021e00b942480ff005c9a5406d802e4cfa035c01726a5017e00b933c80ab005c8724053802e4b2a027c01722f1012600b916a8087005c8984039802e1d1a015c0170a2d009600b802a803f13443608748801f012403983ab06f24f641ac400b85864412002c0470c690006002801f0002003c07397071b8d001601c801f0016001400785710002009400182f70e520bc40ea822b0086013c0298dff043a39948c38465010d014e394821900aa461c23280b8809f1a74000800f00160534002847d00060bac392872705ea2cd45998b31009e029c1438b210cde014a027c001001e013c00f4053965a12f426293f509b60b4c80c404fadba39b2021c2f705e208ac001857103aa053423e87250e4e0bd415b80430872395c0278b2d166a2ccc5988b23097a4cea027c2191c060e4c703404385e20bdc11580030ae207540a680531662395c10c8e0080730004007800b029a001423e8571004a000c17b82eb05e21c9439382f50dfa1c2415b828703aa08ac72b8e0104322cd45998b2d16422c8c59284bd060a3f1200fc00b001e15c4000800303aa0004007800b029a2d8c3938001001e002c0a68b6b0e4a2da4002847d05e20bd425e84c509b6211c456801f0d3a0adc5a1933b20f22d9c2498b60803f1c9c000800f001605345b584c5000a11f43928b69097a136c42388ad003e0bdc17882590e9a08d4593401f8e4e0004007800b029a15c4001801f03b22dac3928b69000a11f417b82eb01ca082458a80a3060e170c5b1802f897a1314280401f8002003c005814d000a15c4012800305ee1ca4175872505ea01b40ea9281050a2cdc01c87090d3614dc105802f1629002e00785710002000c02781dd003e002ca4685670085002e00785710002000c02781dd003e0094002800b096e12c417882f5019e01dc20240539cf61b9c73e404f804a0004002800b00bd007e00f8005004a000400589150002010e002802500165aea00fc001001e15c400182f705e207749b28001031e0014012800b0f4e117a005c87b003e124c005401f8ada21ec17a82f12d36119415c821105ee4d9a005c2f510f61194178856d2d360ae4108861f2d8d001600780010e56002c0a8804f003e06fc04f800501a5007e00f81a9009e002c00785710002010c029871f2bb606a425b84b10f4606a425b84b1081a0374a824053802e054439584b70e5212c429e91150f41010e027800100061ca4175872505ea010c29e843f050a1a6a021c017009e0004021800305ea0bac1438c9f0072014c005815100d601fc03d909680ff010c17a80010e4e35cc25882f1096a01fc23a82b91aba4f6c673407f802e010c258806b009e000400182f505d60a1c64f803900a61c9c00581510e5212d4439807f21c501ae000804300060bd41758287193e00e400f81a90016003c178801900d6033c09b80de819f480c15c819e80d706a42b8844f2d51007e00b804f0002002c0a880cf222a14f4021800f013e000c17a82eb050e15c400f871f193e00e4029807f096a) (q (ReplayFast.packedGroup 6 0x3ec171c3330fee1e340a8814f09161cccafc86f284f319a40a88a1712ce145c24592cd0c0a14943798a070e76592a0aec4bb077905260a4814f1176272449a897d137e235c4ea895b09164c9409a87232a8226ec90e93d926520f144da89ad0976103c9fa92a51f664824006869f0d4a1824086815d0fd220aa011c03102f20b0413f827910de008c4e48991137e235c4da848b021e0c8425d8fb2804705e4018827904fe21bc1608669002a0074013802305c659dc2bf88ed128a28fc42895508aff078c19987f30fea423c849966f11fe26a42b6c4c7226515ae245933a8a974ec4abf92fa8a9324cc46093a512a5145e47192fb142d14067938fa3024a3dca1d3c945047225ba171c6970061078e18d831711a100c60f1850111820bfc01888f902f205440a988ed09160e9c28b87790ee60b8c11c88c50c3a08b2171c2e5065a0b8c165451791da11bc189831505c60ccc16587f9065a207c48287772816550c25d88e2874f23e4245931b11fe12f477e89050a8e23e40a882cb119a0cb41ae83a70d3a58b2280c1e3006214044a782ff063628e4263851714a24d3c25e93590b86174c3fc8a0d103e02f426d83f509120d444f7451785fe0c6c237841d021e269419585508a03078c018817902a2053c2a382cb0a36140498d846f062615542a4832d01f64d643bb87f70c9e1ebc0eb8081011e04cc246848b13cd14060f1851b063600c4a4593590fe61fd43fc908f2126207c2a584230a0228fc263848b09b6051425d80c9142202f4075808f0002133c2054501829e15a44c489450a0244fc9738517017a28022b4c4c70916153625e84da8a9728744c28a2d097a19bca6d454982a2053c98d846f06261554196813d0eee03a432781d68a8f0c2c171449f890e245a0f1c03102f226fc46b84c71392122c0f189cf097a554c26d899110920b0484987fd12f9078e189846f062a4c6c17182cb065a0cac0f1895a85c705540a7945883c7272424589d50eee550c4da84bb12c64d8a07ec69d2c9900c60bc82c7058a151c49a897d11ae264412989bf003a009c19084c7021e046c89987b70f721eec3d787e5106653c414a869d098e04d418181a9029215244dd889b0906127c24e8131025e0b8cb0a8457006203f40f187828a93108c24992408a8f05e4163851b058a009c00e811b0a862344a45935913321fcc211849308ea58944d5454382f20b1c28d82c50a220c5ca6f87f30fea423c456909327fa23042a181510a8e241406e84c525b9151e0a88153065e08b4237861d11fe061c479451b85fa0bfc49845119312267ca3088ed05fa1204129948b021e42443f98a1d083a291436084a5043e069c4b744f986a259cc89b446d80024f6215ac32f02a2054c9cb4179ace20ad40bc808f135905e62888179056a11b4b3895df0a16140c0a8808f01ce16a44f7823912c208bc27c861d132a27dc9d288dc8a2305e415a846d2ce2577c2858503011e039c2d4851104722582288c15102a614541178ecb0c3a21e2236d671011e24da15ac1792ce20204aef82b5126a253c246846d11821a742b88511021e044449989410daa15244a945118d3a15c4ad8813088db230423681310f5a423c270894488db0544085810f057624ca15ac2b508da0bfc0859671003a039c0a88153004e055408e811b1d96146c15b86d509ce14442a1451b865a146c2a1c2391189146e18a82ff0a2308e44bc84cd083911b615a810b2ce200741bd80e7010205440a9802702aa2724246811d0236235c765895b08da0adc19689d509d3518caca446d864a042c34e84f50daa275426695950f7622dc3aa8406856b59c407380e90102577c0a8814f056a0aec2a181510576142c281837b0b5215c40a782ff08da123428884e90a36043c11c88c50c3a08ba28dc14f0a220bfc0a882bb0a16140c2d488d1063604444cc84d10e66186c07d876505ca04f2274c4e709d226ac39980fb133e3bf442c89a889d3043c48286a909d111b60a882bb029e151a15ad67101ce03a4aef857102a2054c0aa869d0a363b2c15a846d0daa0c542a5854d0aa308e44bb454d85fe1234221c4430665152e34e85711392275446b848d0a9322cca06451b8d3a053c28d85439322150c46b451b829e146c2a3c8f9134a150e08785108a370bfc24684e88a233ddc0fa8f2c89d31bc444c87fb29be4d644684443a51e1bc20bcd6712bbe1444281815102a60074013814f0b46169c0bc86fb0e0e1c4c000854309f2039c11582e52b320cbc08d87750aaa17f49ec844302a213a47ef8f8311a204444cc44e98912121450e4443935a25fc27489e082f3577c2d1967103521444281814f01d2039c221931b0bf640548118fbd1e9e05e479e444381ce03a40a8815308860b9411585428887144428186890bf6146c99a84428a371444281814f0bf64cd428d8508888724d44608951128a252c49d83010885150e2a1892f12b6091c4ba45438a8624d4120894a8a8708e411d89c48a4f0c1c2e6841521b9149610e821b1e95148624495528a3f181432b451d8916554a28dc51b1496173c508451b8ba61734503451783f207dc79a41b19dd606c47da450f82a2053c38645099f7607d479d4501947226243378a3e89f305440aa88a289d70c8cb0c94e889d3139c17e83330fe622b40a8948b120a23cca9c84c929e6) (ReplayFast.packedGroup 6 0x6f600a824c8377005412541b9802a08d20dac015044d06ce00a8222836300540f941af802a07620d5c0150379068600a81ba833f00540da418b802a06ca0c4c015035d05de00a819e82ab00540c54153802a06220a8c01502ed048600a812081db0054076414f802a18d2069c01501a5033e00a80ce81470054051409f802a027a043c015010d01fe00a807e80db0054036406b802a01aa02fc01500bd015600a805480a700540294043802a010a01cc015007100ae00a802a804b00540124023865e0cb40d0401d8b86528200ac0150e221c340a7832b056a27541de88d6802b005400e802303520b3c38585470591053e0aa81530045007600a802302a2053c3c2801d0c9a05540a9c711048a271200ec70d02a2008c11780e70685005601181a9002a054c2858503037257ac2d54015802a054c2378711126a008c11b87090a2a148200ac1ab004606a400a801d012216840dc41ab804605440d881ab036e3bd20d8c02302a2053c0d8415382a614860118151029e3ef40d58fe282a7008c383870d0e22273c4df84bd02aa09144e282b513aa235c29081531321148601181b902aa09144e285a10a4226b2388c71100451c36011870d0e23090c0aa470d8046256c11b81548e0f1c1c384c0230352142c28181550372090c11b85ab056a256a383c02302aa090c11b851593aa256c46b802303520b3c0a9c32b0779008e0a985150045054e48788bd02a2054c383892b02aa08e40fa890c8e0f055411c8707121a0ad4491415382a6053c17f84e712151c1e12381548aef12ec2bb4705817a49c237ec491071d1bae30d94be8dcf042caa442ab849606fa013c0270c3e1c0c26786eb01ba108c249822f055649dc373924a855708bc24986c90656474c118929505560ba417b86fc8e07108c24984cf06e2024a37ec1ed2b6a053412585950e3d1be618090908ddb2d64531857716811bae30f81510c7103860c880e1045d009e2d1861f004e1bac37f86588dd7168c0d285a3004e124c30f86bb2bbe03742119351035d06fe02a9094804f133c01383cf25c1009e267849323a6108c23883730dd6187c0138015037e046a375c423099e124c238837106e6474c2d1824b0e3e0b1487490948dcf49dcb6245ad8cb216dc32d455f83b6011c0ea43e99fe21cec7f943b184ba10aa002c00507d214d40a781390abe0ec42d685af2a3a0a9a2dfc5d703ee16fa371d3d910f51b86344876d269a17942ec87410e360b9c2c5876300551b6e212840a8db319bc81086028d630c4c2aa46a58a6214bc2be42a1808e4a8a07cc2a5054203e2351c4c52aed1a8693e83f486930cac0f2822b03321c9418883492b7a014a1a4c3110e4a0cac0f2910906911a6e26886c10ece0cbc3a244af86a60f0a233c7b7211e424c42396230c86137217ac76708ce1a2417a416785fa059a112c32d044906fe19581be889b12bc22641ff800607fa01fc03f069d14fe1c9853e85570bb415546738006494a04bc05d012d117e3b4845e889f1924860401b865e113a009c013003519ae1618842828f13340a3414b85de052a002c53500090ede17583b68c6b1c94a624633861655320dfd573037d06be26781ae8c4b13243f742a7833e0a9a304c2ed24b5180e18196108bab0c84b0d4227865a089a2e4c52f2c1d057e285815e82430b0c09045c1864253c20c4c32d0311052e17b814a8b1313441fe87448b0b097c33343eb884612441f54583899e56422c0c76726f515fea5987f28ae71da4a5e4551834e18b420d80ec88db4ca42364549897a29b4b5c849b017a512c5ad8b3d06360bf420e948b0216043c5bf8b4f084615245c8847509a20d7419686d505a211ec3bc844f22b20aea2a4c4bd14da126cb5c8b5b063602f4a258b3d09021fcc17e948b16fe108c456841d02165b0434e9241092211b22a1c1e528791496a4184da88df0c44237451b817e532228bc7252c0d05560aa851582a6053c273451186564f12287c32f05f1139e18788e082ab24d4011890b049208f44a58155125d07d60fa9358877b05440a983bc82ab24d415a84e712a623040a8815302aa253c2a4832b077b08b411586050ae505562878941099a05440aa851121221074499810b0d920ef2288d67729aa146a287d48b2a8259dc28d94d5129d138ea0793b088ff094c8c241b982a2143c0d581b91fe90d0e0a8814f068606ac0db8eec88df17b4b51444d89660fdc238438f86ce0e3a1f3c27f05950ef619582be874f181ca5a42e3897a226a13cc2c1089907d63f9908f115a152a0f1c30126b1075e36083e682f312f40aec30109c61ff20a4d0cb08fd00c620a92a8804705440a78179006219a401182c7058a1c3c38881d7011e03a4344814902ba078c28d83330fea424cb37854313510576013801d0236053c49a899111ae26b408784891e5e07d47bd41498a2226fa011c03102f2140c28a80230d360b2c392846f062a0cb41958149074e008c01885030a2a1a6c392817906260b2c2378315065a0cac0a4851b0cd20ccc3fc881f04f223e448282e3098a03ec0ae886f11c509e601180310a06145434d872502f20b2c2378315065a0cac0a482790aa2253a13cc0230062140c28a869b0e4a05e418982cb08de0c54196832b0292146c19987f3211e131c0a280c90ff2207c3fb878d115a19a40ae827910de))) (q (ReplayFast.packedGroup 6 0x1523b8c4bb0ee11f5616c86f10e4654fc3ea89b68faf0c4c16c86f10e461f5c3ea886f136d1f5e39293d905b21bc442c84c507021d7434086930fae12ec4c082fd2aee181407281888faf0b643b886f08fab12ec3cd88d88f8b58943f946f185b20a9c3788a1e8f7b1e244d046f18e4623bc26689c10de229040f183010e221fccabb8a03211e1814a5193b08de327044778329099a1d2c39283130702262c17e86f1083a4d64abb810b0fe6181484788ad27624b5490e80c90d3a0f3c28984530eee07ca378c9c1068228ec47786f10fee1e343d787f3211e4ec406487bd0cd21bcc2b884cd115a0ca43a986050caa1cec32c47bd8eba1e8607d81330102599a378d3592bca0bfc4c596ad128d14864058947103214821f0d3d905bf0f243948001289a01ac248835126650b6615383e105b20b7c5208a1f148e530c4778a3b13821dbc51a831b0702262c17e83330fee1ebc378831b06661fdc3c684230eba19a437786f30d3a15e44f4849123451d7642c95570d611bc626880fb025e108c085810f097226842c4c6d50f4253621c0c1090702216216fc58905be12ec1f082a705b21bc43de89b714321dbc3ae8a088edf1da4974876f26351d7612082470eb91ef62c482df07c20a9c16c953f0de312ec52c835f14250b7e15383e105b20b7c4e882d7098e240216fc5890de2275c392833b0672236409a84c724120b7c7d9810b09a2554c4c986d529b21e8e21184b90f430fdc23d479d89221112378c5890f3a0b5c26384d10de223d41208247118e4b3c461479d85ae131c48346f188aa1da498588c30472231a2c4c2a707c20b645188a2f137a0c4c47484c706360b5c25d89fd0ae602f4512944b130e0bf419987f9103e137c20a918b13c50b662c48a1f05b223a22c4c5890f3a162416c8589097a23ec46c83010f4223d4a7688d3062e537c054934f0fee19bc2e1878d0de2233a3d0c8d90e4e1f0c9ec88e48de31e8430d80990d3a19442b886f08f431d8404c88ce8e9b1d143b2861b0ef1162652387270b1228ec47789c106360c0439383330fea424c3fe898b27b2512c50180bb25ce251a2c4d3d908490f8615383e10f4216243d989bc8b1316243d98a2e8b130cd419b87bd143e1e8c5019311146a1d342e5841113d212542c48367096610a4a84902d20ae14e40d647a38f8a1e8a3e6c10b08e91f162688727048e0ecc4a347c388261d323dec2d911d21ece36084528f4b06ec1e681be8f474c4451a47a1854e291c1f08a590f3b0b64483479b86760ce409a84c724110f861f095eb0ece2864a9f8a308f074aa4240446981f621ba1f0c34106260cd419c95eb0ece291c52684bb082644a42e183e1103611a23b8c4c505ad0b6626382d88e0f212c26f4425897a12fc50142d9826a0ce419d8721097a1fb4424854c85af0cec19c84db0f3a211c16c82d71015052625e81490ff90a9e3cd842502260444261844b11b2234c15380bd017623943b884bb05fe1e72153c4c3066a512c46782fd0f3a12ec25e88e512020c4c42c82a709021fe440f84df0f06550c47a84150e0d1e0e21e843f23821cec82242a78be20c743c182a7120d1e7619d83390a4a0b7416f92088e0f462c46f45218ba60f92212c79b066e0cec26184571066212c26d84bd0976109441b87b3120204bc07d88e5062621ba212c3370676130c22b88370f7a04d42908143286a0b7c21284bb097a050c192870713a2264c4ae89b7062617c4153479b91de14844e04797879600aa212c33b066e10923c4c6c908a51e163d988168e3f1c8c38f478386320c6c463477192861484461476f8a6e176413a87608e2304d419d8339097e1c423b1c6690d611d3619a83390e9914862658521224a5b823aec969259e24f23a6c301097e1d323aac2d520dd1d362e587f125ed1096212883108ad1d263f983328e8f17dca1d4733826a0cec19c84ab0f7a050a31ad26b2a150ff619b848707fa18d238fc13506760ce4388c80b0fe6078a386c3010e130c6c20e4707ab2a050c18d89d68dc31b548d14635826a0cec19c84cb090e1fb441885208b131b048d1453d84ea111429e93448aa31c8409a833b0672202c3f6889f1162536c374940c8a8f1c8419d833910024b0445b86370ea50ff61fe88351221148619d83370222115a28ac12f1e521bba019c2930065142e26994d6869b564c34b9464851b095c962828d05820d32281c18f03e9138e02a84468837423c45684e286eb0f2418985f101861c9425c86db0356106c213802b02a2562ca878375004911be0f2809f2962569222ac5ed0ed24ba200ac70306ce0052229c703099e124c2118471234600561b98001243a0f3c1e88014884b0ce419d87ec87fb127424d86a708a90fb6344967308820fb421285df00550ef62d083c280f301e443b43b3879202fc21a941286f33be4803812b1ec50da617690b486c70cbc85e41858b6e566a031c21900c606120b0c2670f8a0582150c1c105410aae2dc802a802b005415541bf802a06fa1a4c0150dc10bd600a82f4868700541a442b5802a1622153c0150aa1012e00a804a85470054229429d802a0d8a0d6c015035909d600a83fc849f00541b4424d802a0de2125c015076502be00a80ae834700540d14011802a004211ac015054d089e00a82a28447005414e41f3802a09d20ecc015049d) (q (ReplayFast.packedGroup 6 0xcbc30e82f9217a436c3b5850b055b0ab433286de8f5313fc3d447d5897a137486592e68f972fe43548bc08e231c4457b47c588fa03eca9847c3863a0c5c68047bd8e52442236dc7290db51e9618e831b15ed1e6632e87878d6e20b43cc474d86361d32003c0070f0d1e7600392628f33001c415477d800e1df23c8c31b06322a4a347c67f0d1e05da1dec351092e0ef23c5c5a3220d1d5e182917e8e9b0c5c55c4743a7fa33fa290c76b0a411ce6a158d9a8e6712f441c85688e232bcc3548ab88dd315ec3c892f8842b1edc3dc877b0fca0852370d633226505563b386870e8a1ae40aa46c18cd21ce227bc4f72691007625e802f003a4a922dec78b0ff916e631b96bc8afb168443b4551a7d20932290c7610c361ae49f480a3046a165432844f1809e47b222fc257058252da1dbc1e5065609dc8469457076e066c051444d820255f221cc44d243910b619686d500210a76127829d08e1109626884230e4a15f4868869305ca0ad42de874287fb11f437843d3808615f212fc25f27190de61a485e50bb20dbe36286bb00550d7e3b4962b29350cde19686cd0ec90cd6214947685d71c9c3a182e5029e12e42dc90d085af183c22f42a7879e2192032c6d5003500663748734800f0b5c1758a3b054e001c1fe401189a61d32003c2d706be291c21182eb14760a9c23e848d13d21b8416b82eb14762684153848d13d227040038771292210b4334842514820e0416b82eb14760a9c24689e908fa0b2c1b3833701d20de2003c2d711de0bac51d89a1021e0a9c24689e906be291c2688727084612e423e8335000e13c419b810702120b2c00c805506de492c037807b00223be47ed8f4d0432019200cc4d100320f4c87491d31efe0d4c13a442d85ae1dc442c86691482109621280a887fb121c50f435f85ae23bc1af82d705d628ec153847d090e287c21189c107fa290441e898b0f8a57921fec2d705d628ec4e082a7090e287c211848d13d20ca4266835f08fa0cd42a88301084a1074abe8351025204248018f0d011e0b421afc2d707fa0d7c50f43fd85ae23bc39182eb07fa28ea1afc2d706be29041c0898b11de0ca426682eb14760a9c23e848d13d22704af287f3115a18d21afc2eb0e961cb43b9433b81f62162175c2d711de0b5c4e0835f05ae0bac4a38339861e4ffa175c31b05ae10b4520813506be1b04290944b027a262c1758439026a1c8416b833b0672423c40596e1084a4f6450f46c1899613341238799143d1486050872105ae0cd419d8339017a02ec50184250a410d7e16b89c105ae0d7c18d88ee86bf0b5c47782d70e22280c084898b054e11f43998a35090222043f98a1f115a108c1af89710d82589452346c188461c9c360847509a24934238807d0972188c31487a486bf0b5c97e835f148d1cce16b8711140604244c5848111021fd450f9661128e1ccc01389708e6704d416b842d14821c84b0a82530f791c4616b842d14821c8425f87570b9628d447787330e2213345234733a622287c26587328f3328d49888a468eaf0b5c2168a41097e1d5a399c1110e651d5e16b8109131610b452084b18962588a216c2d7054e11f44e082ab143e10b4084898b110223ba216c2d7068228d44e08859048e02ec4a3404b884610b41e4957d009644da00fc76b003d1bc699894208c6b0d9c3a987510c0a1a7431a43ed8eae093a16ec5310a5e1ac216cc3732da90b5e16b82a70de20b6416e8a5908fa122424189f503ae28ba16ec47d0626160424182ab14610b6637882d7054e1e74241848908fa0b6416e82ab862644a4392842308a61c0c90e93510d760aaa16cc31322521a241a082d901420fb43e5908313c50fb609a83132252170c1a084c50e460cec19c9329144a0fb44c3926113fa12ec209879887db4ca44de8329026a1314391833b06720bf42409091083a55dc3f9899b02161814303908f115a202c4b693b12d8212ec064869d13fa42dc1a885f103360fb216cc4c50e462164a2581070f8613e499489fd130e28944de84bb05b2505a3e1c9e3084611b4220935106b11e76480879d090628ba3cec47d0e3f108c2298015264e5b52378c2a705ae1c7c378879d091227c499488fa8f3b122c153471f8916120c51446f188fa122c2418a5314aa28a41c0898f13960bf447d84d1098e0c6c20e810b021e474c36a89a685bb120c47442d986760ce416e42d785ae0a9c23e82d90912122c241890711f6237c0eb88e885bb211c429880b0ff60b742404547860212f4442966e85b312f4390833b067204d4263880b0fe6078c23e89d70912122c24189cb135e075c4de42d7854e120c16b88e9137a131425e871e85af0a9c244848b098a1d2c25e872d05b20c7438f82d70c621f0c2a3877511ca36ec9ec42d991b24ca44d742d7898a12f418e83010e3e23ec46f88f50b4255dc00e934e854f0b6437882d7054d1e6e05d820c8ee3108c3ce42d78e4612f43cd8efd11b10a9e16c86f1054e0b5c517831311d20ca43b889fd10de02f44de8109130e12043fc881f09be0f24ae39137144a10544f147718e4612ec3cd42d785b21bc4262877113a21f5450984bb05ad1f5623689008ee30b6437887d70faa54fc18e80fb0e4a1dc42118381130212043f987f7115a1ebcb60812f0d3a042c267921d08f60f443efc37300a91f6690e931f07a2) (ReplayFast.packedGroup 6 0x1cf43d184f10c361e9e10e89028f47131cb3584dd108e423c39e8849212644cc3b1ccdb25ce2ef239ed13319a113c6b3584c709ba211c847913319b6335c3ab943318f5129e0828ad10e422acc18f8ac709e229dc0f0830725ce1f5444f88a9094e1f9c40f82532abe2a84a728ace89e30414b3587b3029f2b3caaf814f1091114605d80ea803f007c0a7d0932866216a082c4d1020a30dc54684bb098e1374423884d211e1e3c8998c25111a0d74a6c8c3f0ed2181461e814f172e173c32382450ae215e45928c3506ce023c46e414f898e12ec26e8847211e44cc2068c24820b13443938105111a536436a94ed029e0c942288d271a8212ec2458fb302161e8a228c451020a053c26894d929da0d7444684f10aef08ec5e644f1898e0c9430284bb282e1e4c423884d10960324847878f0f1a050c11d810b17aa122c46f8bcb0af2191c2e187630de51146082840d8daa220a0a7d4ed0daa2b3411d888314ed041626881050c361da416b949b0ec21144172814e820b0414149840d1a4e13c466b440d898e1034a0b955f055634a2278c10f0aed1036423908f226608ec5de4293959a08ec53b41058aa2041424d84bb158e334439e8d28820b0a4c19284c709ba211c847814302161e4c06485510e4e04148998cd90916067c165901511b220c4806410585260c9426384dd108e423c0a1810b0f26032418884d1017604f443f8765248e0bbc1b992db00a903fe42c840d020a03fc1b984f104450a4e2a88ab3159e122caaf884b0f5e1e343ef819f059602ec482885901f604bc099808101d6404c3d382931fb91f7e425878d0f5e1544567848b09a202ec42c80fb025e042c482876505de4b6c3ef9206920b1a7436886cb0dde1fa43b141bf8cd206fa481cf57080e08641088fea92030bfc47948ff8eee239a47dccd711ee3372383c7af0e0d23e617f94de91eb0c04479c48b255923c63e8841691df15e4b2648ed9a8223dc6a4437989260de49a6456586ce1592110c221052923ae5598acf0c7f122c262863e91cf4ba498d8537118217f2461c7932ca6597a0bfc1d910b101360bf8051009a2162438c21121d6185c203470382461492049c21111ce5b5201ac8c30e06133c2498423118206ec2208445006a21c4299809291d31814a5c416f808e0114219816e91cf084488548c18e5655c216ec2dd0b5122ee1b384cf297222bc46040338aae00ca317d413018e22ea2d7c6590cae101c297836706e216ba2d9c599005503162db855b0c9218ba059c1e5018a07942d98191034257b405948e589163632471c52f2b5d238626894d891bf0d9c46d88d891bb12441e048d395362a249818a98875f10a446943ad875a0ebcb5b48db899e101c20288af08f6162436b88c091b3133c20388af23de11ea46bc117076115962678407080a49ac1e7856491a71b3c2c248d1882e554c55545658ac645da0d9c399250d024e21186590366159404945adab76083a0d9c65b0b5a06cc0dd871a8fdf1fbc7c448cf89f647a2466d18d204d231e32090670c7641b2320c6370c8241a2462cff70419230e26784950b420d9c32c865b2c3e185c05141858a76083c0c285f891834d1c31748bd94de297c47b8a689177082475b853b841e14ec10448b3897a12ec62c48a386de58a4a53439787460e5c78242f189120bc234cd3110d3122762458d489133104c47b484589a24c2a420c6590cae162c051415b89a217842f9815b04ea4462024c2ef03d2210402480368f170b1c3c543df84ea0f7a03ec42308e201f48e94699899e0c2430d8099112e1144a6c884507be0bb4365823502e21a649c344b58916363a1b6c4932a3a108cac984b50fd20db40494895863a0c5c561489188fa18d2446c4d10ece4bc2032c4d100c922165578973156112d6249842306221a2425a9129215a3e9a441c311099e53643108627008615547e087e890ff0c4421184cf0d961b443f482a700861552418c3f708b902ce41880b30049143e39381e50a1d21e6021875c90ef0594aa24873841e0834028804e8f27131c3c9486d915e11ea434c3c90869219608c858989a21622430c0810265217e08783b8833f0c3c0cf86270d621fa41f68334881b1344923840d0d961b441e787e9044d21760ad80d090b72a8456887fd159d214608c81170049211630d876108a21b2c05182350b32194a416c16521150936362882d0499210e16092aa8beb095c15f45e38bea178c0154831906200921e6c3cd00a9210612b86d7056109ce001827290734c8c29f88f12055166e64c8d492606352a2c8c5910b3600aa416c6bb0dea20b241ac423036643ca418c04f21d90aae24982aa905b1fa4358482b8852199a412c423002a5b52410c5ed216120662408cca8e3f124c38f48178d3a114a40ac4811559204e98d86b10bda1dda406c1e50411202656683f315a111de0398476900f18749264803841208342978fd890031a74af3822e8fff185c32c47f181da4f823f7c1251ed11a1e08084f100a919ee302960c88df063c15f43618eda0c442f683610d0e19ec23746bf84ba00920d7c3130ece4c6cae581af0cf61afa3f6c7670d0e0934b0486bf83421afc77445518ece1542226c42708991fa62f985e100551f5ea0c861d065e168c3b594390ebe1ae405146df9b3e43ec67d42ad855a42f2332c1e50e4e)))) (q (q (ReplayFast.packedGroup 6 0xec419393f30d3a114c02443b1820a4c9426e8847211e012456991330f123372024c10507620c6402484bd097610343c192bf0d8236323c1c4bb06321e7c36093290702354c65584890f051e7e25d8ae909160e040148aa48d83122c20d892c881b12ec25e8d911b1e23cc1c082fd195d01261d88319020a012426284dd108e08f4206841b0ee6131426e88530ff6120442388ad110a1b0446e8b068d83411c4b98ac114da0b0480a440d87620c6402482392d7a1814082840d0d82594c064882c8d83041426284dd10a61fec24086c1102a5ab454146c1898a1374425878d2d7a18142458433070229ca219c5ed10261b0432a440d8632131426e88530ff6120411e823910961e343d78847115a23dc20d819f95022c045348aab0916411c0b2841709ce204c12b82c105de10cc33480fb0a2901261d88319020a01243b98861098e13744238853211e1fec899823d0902078c80a8d1317220b046664049820a0ec418c8049081a131cb2984dd0192211c8479133028608e411e810b09ba214c3fd879f1a222064606819f171d1e7e26e88530ff61204425878d0f5e122c47982fb0f360e045dd479b8bda1e7c6448813017619a442c80eb041e083407d912305e60bbc28a440d86322c24479823d04720bf45378a87156205942f6879a80931ddc20684c72ca61374423908f22660c6426e88530ff6120411e82390e4a090410e92e92636105c6058b8d198e17cc10386830582139c024902490c32c2447a8b0a881b090458243b1820a4c941d884bb2cd62b1c6968d29064a122c26f8847211e22b49d88753019221aa1d8c105264a137442383b108360414206932509ba21248498d2d0b36352c3ea943317b110361d883250f260324430840c90d7181441648618626230441688438c2e07cc021864b0d6120b64608725080e1f641b888788fbf02ec3e6c85901d61e9e07d88608f3f204c34a868302ee0622206c3b1064a041499284dd108e423c0a1810b0eee10349f9869d11ce0c4440980bb027a118c21e9330881b041499284dd108e423c1d8913311f60c940a1810b0f260324425878d1a8a1d14206823b17b110364768d451a4215e4245840c8e8b0d9c46d43b1820a4c9426e884921262b1c56988eb064e23dc4088acd0c0a0ec4568877310b61f5412b8a770cb2195c10e821b0b863d647f6914b06d6071c92a43b1820a2b4c992872510221814567848b11d6137442587af263e0cec23187d907a221641d880b500490cee0858117025e092c19d44a791ae092a206c86b1025067e2f68257105a059416082ef03d2421415c86d700bd041608284a7098e0c6c0cf840d116613744238853211e1fec0a1810b27fa12043a281e3186219ac610474583c610b4618440d8f660414253819f0e8a0c6c20684bd1b1a08e44798bf105fa02eca258cac8e8b041425384bb081a131c25d84dd06361f32206c105094e131c26e8847211e067c9fe874529da131c26e8847211e4ff43a296530c3610323a2c77906ba1d12206c0c90f4d067e206819f0f3e1f7c62b479f881a067c08284a70636131c24588f309be0bfc17e88471736305c8478143028a042c06480fe833f1dbc3ef840d020a067c120823917d9067e08284a7081a1e7c18d84d1048233c46c494d911e60bf40cf8ca88f3f131c8998241211e1e7c6c4440d820a129c18d84c709761374423908f0286042c9fe884308ea10343b4845506ba2e544808c2e881b210c25384c709761374423908f020a4ff418d81430216214c3fd840d11b21b541968903174224046374903863612041238b93255609241608b0c91b32e541238c2c881b210c08284a70636131c25d84dd10a61fec2408847211e4ff40a1810b2ca6032420680ff1821210e3b78105094e131c25d84dd10a61fec11e823906361204423908f27fa050c08588d912061b541968241176a210c58e490384822f1246cc4a7020a12ec26384dd108e423c9fe840d0e8b090420b40ff8176067c07f44a7820a129c54883190e8a2bac18088f315d209049888ae68e8b090411c8ae708aa29ea253c1050e8a129c54d830111b22a5c9888a9b0602236454b8a9911e60c5ca768a8a91b34bdc454881f09be557c23e84891532075c54744a78fbe2a6424584a709be1da422a885306ba29c43fd88f915151f7e3b3823384660b942c044a7952e091c53884a7062e103454544a7952e091c538955f10a61fec425878d0492297c24584d10902129c5444745820a1f7c46c931111b20c643a28239150a23d45414745863208f43a2830111e629ac46e84df08fa122456e83670b4a023c1e048dd8602520a3a2c4d1160e29b447982fd155e059405d820d09ce17a42ee82ef04ea1d94325874491b3213446184bb0632090411e8b0314d20c0446c884910a6424c3fd96230e6a12042e1866927d62aaa46cc4df08fa12240eb8ada91870c641208883960623d458047df820a1f7c3b7884d848220c611c8a808fbf041422a831909a21544120823d14d22c0424588f309be0bf44258aab0f1a129e0b2819f120a531c273410589a20414b3584a7186e2a3426384dd108e423c8998c2506ba536430d84c7188230f43bc917f0eae0b4c6098143021619aa253c10509e2129a3e6c847211e1f340a144f18daa114c21644a7820a59ac25384c7118613740648847211e) (q (ReplayFast.packedGroup 6 0x18d445c87fb28662052231c31906362a62141c3670976122c03a8773049e0a0c26393292aa64d8c7d9841d0196032408582ff1a2631e4a5c8513181e185c367823d0146573c5c84283849e122c25d828316162a749a7823909220f7454380bb1e810a0e245827f1dfa181454d823d2ab229b203ac367099e53b403a424f86320c7418d8a9c81ff1594024c4bb0052104c20780070f0601246b58adb1892122c26393631f66136c29280cb0192042c20482ff05fa35b46b78be101fe3272024c0070052104c3c18049049e36cc5808301098e513c685842d08c5093e20987830976122c127842d0dfa131c14180cb1b6d1bf65818efd1609093e24584bb082e554c54b8b03047202a4540866f0176512c46840498052104c00380490f062c041278463a65236d2127c3670976067c68586d506ba093c23e926b08c5067e263944f05fa0e046614049800e00a420987830976122c37e8049160a2a5c262940b013a211c42582ff05fa22b43d7878d047a067a3c1c31906362a5a37ec007091612ec014841300922a5c37e88308ef703940bf46fd8176216437e80d701b6015237ec31329720fb437e441d8636131c20e810b07d50126263824f0a4a0bec02440cb897a032a3acc42301761d0683e820c8d3f32b4a198bf08a7b2ba454892bf15d60c64065442589160c6c206c4bd0199102620d8846819b0c0429240cb860202762458524805b0c6418e8c5a800f00a404e966b084a14f461b8ac71a2a0c9420a84891a4e001c9888d2d04b24a949b18fb30d3a1814064810b0819001e68a8489098e04d46958721064a26cc267966b089634a49b184db1f66554c06480cd01962124085810d19a2424c21693031a5a323413f82590c0a1a7c98f8409078a0f4490481030842009401680068a7b00a4212809d081e104c68d8ac50a7a4c4438f8d2087fb131c45887b71092503497d95952762136c34e8605021603241fe453d881e347c68e85691092424c9739303179650cc64544258e8214f4014874103ae03d420984248e830274b35874108460fac248810b23461a743ac932918862274b454759951a2b3c4948ad28e830d9c267809d005210b43a080758c3652e4a859087096601d23a0d66b0e7e104c6948ac70a3a334239fcd41159a147420b40f581ea2b320ebc49503ad14f624a810480eb0d9c26783eb092201d4874853d08e11bc6568955319b50886192813529d2043c12987b70f7252d43bd87e50441027604e85658626230442185158e4a20b43ec80e510b1144e267886c884b34b49948ac680934d8c7d980c902160122175c48b26522b3a141d363254a0324474427f89164a92119c30d00be1d0204ec09d005208cc5638d2d1a4e10549948d1484670274014840f082612ec68d8acd055630f41928d451a82122c9d28fb326c6335c08580c90e8903d69948d44813b00a43b7809d186e104c61e409d80520274119835d09a203d45668d411a4e335c263848b081e44cc0878d1b0f720d9c3d7812f01f6108c2128491088a11c439f86d107da0baa07ac415082634a468a848b107a1244165901a813b1d9c04e8acd1a82349c192848b081e12ec1278d1a813b13443928415082634541b3842307d61244189838108e203d42b288c110fe1d6404e424f9f664d8c08580c911bd041621184cf06ce16848d1961f07760d4c1b78177210d01262678367297222bc127847a8053112c08280490a2600a4459827f098e0c6c26e88471092214c84790930ff644cc24082832d7a59942a785150dca53946108957182e588ca6d86c18b8e17443cc4515820a01242898029116609fc141831b098e137442987fb090214544b98c208a8325cc62c4515898e137442987fb063650cc4b98c7512022e92276c5cb2c450a0e45984c709ba214c3fd81e318f109fe4598a9d29ee2a6a014c2ab0a26012413f82830976315c1c0848b0052305a141c51305060c6c263804909ba594c425885301921ebc3fd84810702307c24588f305fe1f7c5c9427f8626144c141831b0092041463b8c5b091623cc25d84df2aa60bfc17e884b18662e9c61187af0f1a09fa141c513009204145488a9d09760c7426284dd10a61fec2408381151109fe12b80bb1026216433480fb04fe0a0c27685148a270124082844b18864c9461b8959151a0ca425d881127e613742a788471092423c84991330a2631043ea8b970a821b94a728c13060a1cdc39a85c70d8115066208c3f260650cc60945138e4a0124546810518860ca49928c3709761374423908f0286042c9f9869d102218143c980c9248e144c1b9921d1182010c1e881c180aa1d72024c1050092070425e84bb05564afc1d8c71f1b2107061d883190092041437881c111ee08e411e871f098a137442987fb0902212484996bd0c0a1504a728aaf14c2168cb4196228a832c0c5558a81117a588ca6d8165058e52620e0c6f107620c6402481050a82131cb2984dd0192211c4248853211e424c3fd9133028608e411e8481021653946668b3f17763224b1180bb058a486c2e180eb038208322a0c319161608e454380bb061e5394558842309261204258813d0ff2170c07d8101103e083c106854710e6137417786690982110403e85410d92228a378c2ab00910ec60248105076212ec563871f1a591b062e8866d0f0d103624986f08763) (ReplayFast.packedGroup 6 0x2de19790a1065e07940ad927b211602dc0b8885c820b131c25d8105282e136c2458db48c53505c2a084da82e70cac0f2835d11c21de431483110686036428787bd04ba05ca3cfc58925ce565a3cec76910891d0606e861f0e8205d40e2822e8f372b4441f8a768f331c9419581e506220de41a180b7015a036401287c911ad1e0e06e95c08ee30374a5c475981ba187c97f474181ba187c397822f038e1962397c0dd0c3e16ba31fc4bb16062b0431f8b068deb181431c46e78826018228eccc90a3a321a082c4c70976136c26e932902091b1632f8ae08d3f2a7c8238aac8d3312ec26d96c90cbf037430f94b88af7009c00340fd8af603f2326c0dd0c3e4c842d7463f882618fa320c1770cad18be66486e11a1d0bc620782f08b8b4ca46aa43fd898a12ec18392e70ba6227c849802f115a0ff423e8635084116262458b068acf2c2c9738a868ac72c0c9738a808aab2c1c9738a828a83122c580453d89162c22291c489151d13be2448ae0891f2c2c55895e1160911e630293e28843122c2448adc87631fbc780411b80f6046a014c029043a086c7a4427f8ace52320f1d6a114e107060778034820b103c209848b1ad503be392921d07a223041b8837300860702030c4bb11ee131426d8847211e1c8c22581350b8a5aac082959527620dc403080c904fe0f140f180ef241109fe302942083c712ec26d884910360f141e792090086197c2aa84210b861eac23c83e282e7014c3f4820f041a07a40278173005500d6456908f099e4cacaca80352819041626284dd108e423c267932b2d56565401ac4b30dcd00b602f947680533fac10c8f56800f04140038035005209fc0f1848f005a4afc25e83b0805b00b429e84ef09121c7c56a44ef8dca112ca0592a527ea2124429854f21261fec240854129b6588c3e885230cba16d435b888710ce1e74277823912c9150662c8cad0c0e08e411e8d8b17e2029c5ba453d805a36446ab8aed06021224283c4c70a49123e0f18007006a09fc01681050a0e11cc262853d091e12f445985130a53106c3f94513890208e434f448fa816214c3fd84090a8111ce6c88d8f15da118e26380ca83c7001c01a827f005a041423181e3092a11cc262863511721fec240842328121c7c55244739b222bb418084c7289e1e2467b4463a57e12f49948d9083c700d4003810504fe00b423184731b22078c5764473820a001c01a84c5265214f2231c7f9103e1fd484987f3115a118c26288912815118e6c88d8f29b61ff43348463195d10b617f830117e109fe3d98007006a01243938105085a09fc30d847309364afc25e88b319ea1f64a27823905f64ffc5f8447380ea141c24784728a0f1224b4a448f898e554c292830119e911ce30d872715d62ba455b80a90cd219bc21187d9088e2a9404d830b2d0e225a13fc105085a001c01a80490052123c239827f091613542639553019633d226acae7082a2b52247c4bd116609046c54473820a10b40038035009200a423984d5091614f46c48cf31b1a119c9fe447388e60c0467a955315d511ce19985250fea131c8498aeb15d21cd43fe8669154a118e084877088670c3c317441d8c9a23321fdc4931049012e248804a869b0c341a6403587aa00d2140c6430c8109ce140827287ef12cc2c4415589a605521f6c31b11290de6188882086c34fbc1b0425f8d7a097a1b6c1e51d9509e61958278807f14a401f4005839e001214ec32308e50416155856502090a0e18885ed0aa904160148035020a001c13f848b099e0c4c211851511820a0c3bb918d0a0e4c6c97485fd053a10f416ec0bb10b10a0e392921d07ee0fec1e888c10702108c189862707da0b7402185130d621d740858f7501f60154097886500de1eb4165872f211e2b549fe8cde84ff354c20a8d88820b159439283130846124428a921d2346158c1fd83ed117503fe06b877a80930c6418d8a90806b00a42078007009203fc082827f050600d438f8a8e806b1c7c2498423081e133c11c8a7908a600d405d88350dea1d02141d311049e103c2258ae11aea131c180944f091e114a13fc007009200a407f83790209075e30b86c506e24992082c413081e1e0c56d82ab1ada103c20984c70602513c3c48ce481ff01240148007092a075c082824f092a104c07f80c904fe0a0c2638145211e1eec3f988b7090218d4a728cc6850712545828b03098a18d418094ba84ff125407f80c9049e133c13f84c7028a423c3dd87f3116e120431a8cc718e608e41b68c0a84ff093c24a84cf152e2c14262863511721fec240823915560db454040ffa97222ec2b1838e809312ec014840f000e012407f827f15ba312c23184c70aca35c41808239289e2f8c673842d1ae650444b594db2c4611f433485c30eb109fe25d848b04fe0a0c127841d098e032c26d8c4d081235d220ecadf1dfa2b82141c48b097653b46138283098e554c0658ce8850753b425d8a8f15be2ad411c80a914f219bc34c8aa284ff122c25d876f049e0a0c263809d09b60bfc13f8be708122e6213fc48b098e136c425878d0f5e027417e82fb265e0324aa9879b04fe18142194283891612ec57084c504fe502c04e860510960bfc3c6843314f103fe0248029000e03fc14180750f324ca46dc830108391e66231807509762c2454c8b07098a08e454194cd08fa))) (q (ReplayFast.packedGroup 6 0x4844249093097613b43188061000e18a411282471509048605b88530ff621248498061000e067c0908479111a1b5c17f86e72bae2c12373c07f0eda18642c586588daf2a0454394d50a39048609081f105fe158c03295d70acd048636b8a810242182236bc0650d322a144b985668d330cac18781e5017642c429d87bd0146027ca55419f816e21248498061000e067c2fac5650c511476af28a72833f12ec112856300ca159c262831d029e0bfc973809d160d053e54180cb150902de424909300c2001c05b814f0d92067c568847914ee163419dc24514c5081e3b88ac4833f4b9c97b8a77060a0484550414f800e018405b86311092424c314841309762b440a7819da5ce29da05bc84921262b3405b818586820cac56892e714ee0c3c0f2842f0242139c3de80a3280e505205bcacd1092424c25d80b714ee4b9c2b28ad0805b0c4c195825705f248bc0c2822700da10a4367802c830b0cac30c86d7045e17d406c833a820b041c07ac10102a102de19581e5085e1e6427381ff04ae216a030c4bb000e131c0ce810500c2136ca0b848b082e44cc08783210f721f9405b944f05aa0a6434e8453098e44cc84787f30fa20c840cf8db2816f122407a873e80c304140ce84c70976001c423884910a6423c84987fb2266105c2098061016e0c6c27682472ca6120410384c7108e423c899830f0176147485881e50a7603242fc8c870b6e42a411784cf24ee061205bc061033a04142638847211e44cc20b84130976001c05b87a30d36337440b96aa816f01840ce8105016e14761268452816f131c423908f2266105c66d875729ca31ea030c19d020a131c423908f2266105c42987fb1092424c25d8061063613b41238481016e081e5e48381175102de4249093098e211c8479133082e12ec27688530ff6001c18781e50176139c85880030a3a1a6405b820710251a66003831b0902131c8479133190a122c96786e71911147618d84810a3a09248548b4e80c3067408284c7108e423c89984170826212c3c6800700c21e8c18984c7211e44cc66c848b0dce33740d3862d0d3a1dc4b268579199d01862638847211e44cc0828cd90916067420b8413000e0c3c10192cf00c23372101c4c709761f62082c19d000e080c3c48104844b03743f7410588d60412101c225063606742638007108e214c84787fb09c20514240810b01921fbc34c86c91236080c35fc6bf176a092458746bf848e090c59d4699800e06741128629098e0c6c423908f028a03243f78849212612ec3bc835d094e2062112c225033a1e24317c0070c530374235834311fd166e974828b0465145e3bb8d451a9222745ec92e9263619a429b86f3048a01342b8857916ba34840c7935688f30cac0f283430a2e03041dbc0d501b21afa112c19d098e12ec00383b70d92166c11284db282e11f42448628844b212484992211a8a352c20984c709761f54317847917b20c2c1618ef1262a0894926462f86560c3c0f280bb0f7a42c429d85c301721cdc06482d30f25182618781e50176030427390b10a7649bc2fc85b72bdd166e38f83b688f31f545e9875717550ede0ce80070ef20d7408288471092424c2cd84a7000d067600380270aca067217cc72506260cac12b82f903d648bc0cd8199044e017c0bf81d905d71794146419d85d6131c25d8007033a1344197801b00ca1a7436586d1076e136c2458815112e0c6c26384bb02461824317944f0ba62f1a1dbc61d065e0c6c26384bb108e214c84787fb2266051424080c925a2225c412419d85d60c6c2638007076e067434c8847211e44cc68880cb1a25067600382eb076e1dcc26384bb033a136c23e848b0e5e11e4211944b02124ca4b654479898e048c30484792aed1cbe24581e5017610bc2e1860921521cba304c31b098e4d3c28e8d0f05fa513a0cec3b70636131c25d884710a6423c45687fb2266138497d854b0902042c3028821104a512c081824b0322067416786092add209618d84c70246027464248218636214c3fd84811092424c05d842f0b86588ca25851c876f1dcc18d84c709760edc34c88471092423c849814501921fbc40cc819013a032c17f8c0e903336e49738c0c8fdf0cac18781e5017610bc3de853b01710ede18d84c70976129c3f98847113e120426d848b076e1fbc22f872e8fdf33249738bb6876f0c3c0f2842f2be20edca0a84e685d7131c00382eb09a2211430e801b00ca1da436586d10fde211c424908f212644cc3b18815814610ba3f7c4c70976136c244848b0ee234723ecc84710921fbc8479093289644cc05d876285d7001c26384bb05d61a6444e88491096554c84987af19ba166c3d0c3130f42035406c80e500aa04f23d0c7a10eb91f26195822f2682066402a475d90b21d7446b86810d261f24125459b8656352c2cd92e717b209ce0f2940104e6139a175c007098e0bac4238849211e424c89984a70aca1f621bcc0bb06f11f663ec876285d7131c25d84db0912122c1758d1c894f0cac84788ad2bd2152c17481eb03320154253813c8fb3001c0f284e7000602ec187813d0c3e1f623f7c8471092423c849913319b633643fe8c7a8fbf0154349868101b21f260cc809f045d080e161820281eb488407a47ab959a505c910932481eb03d468d46299a3603741c741718c5a1dc20adc4bb0c51) (q (ReplayFast.packedGroup 6 0x362c17e8cad049242a45ba43e783ca02ec187820f0b861a641b08443269e0d9c17e94e519590d9e67a8aeb212236420b8c35d00ca1de2016c173003e001c016836709de100424583e7096a05c417f82fd07022eba0b8c443066623cc3f9908f0ad605c42bdc4c70e1244cc0858417082a0fac66f456b99ee4ff457643e7a59e02ec42c877710260f9c2b4c43d203510066c4840108520bf40f280bb195609248548b7289df0d9c00f8173005a110c0038379096a1e745f98aed05fe131ca27876f19ed12d600f8173085212d453d856b156d12d600f8173274a2efc17f95d708e707043f9442997de0bfc2004367803e05cc016800706ce11cca0284d10886006c30e869d0d961b4440a842d08521002221c31706362ada214c48b0666110c3f98571211e19542e1934f19ea4ff4575440195d233cc26383ab8636513a1b3c4c5063a0d9c25e8301019610a4a278cf286cf363467a93a515d500b600383670c52001c1b3847902e6007c032802d17e612d457682ff07564d62016c00706ce05cc01682ff0802122caeb83ab8fee1ebc3d0402d800e0d9c23c8173003e2fbc53d848b094e1eb43f9802d2bca2eba1b3c173003e13bc3bc835d08e6131418e8569085a0eac1b3857b1b162bac20a85c48af7032c1238d8886cf007c0b9877906ba0d9c2394569800e14561fe800304ee1822277c173003e001c34c8065085a11cc262831d0756100414f95d7257e129c3f9440182e6007c0038ae9094e1fccaf28cab0486117c5b943ab97de032c5f84367863a13141b388f308022ba20b9c01f158e007c0b984c70f12334439e87b90fca539464688170b8105ce00f8173179a34a40038ac70756349c2778d2b0ad233449d28d2d0c5a14522b4c01f1a5205cc5e683ab1a4e13bc3178d2a8757007c694848b07563344aa993a52cd61dbc69643ab800e007c694848b00ca34b425387ad108e15a43d08d2a82b7035406c80e502b505ce00f8ac701760c3c00f8d290916001c263857b02e6334408783212b020eaa0b9c01f000e11e40b987ef2cd6182c696457b86f21a6426ad66b2aa633420b8c17109a911ce6968aed063611ca2b5c2ff208e4224aeb451d85fe575a277c5692196061a214cae90ad62ada210ca7b22662efa1b3c4dd09be12f4472416b82d607721a9c08f01d50a7e262831d01390a762cc8600820f01543ef80d926361ac432587c881eb041c07a87c8840f446495a822e82ff10a49c641678c32559a0adc05510b1048e5418a850ffa29ca090c32b22d902de06e915c80c3187c464819c803f001c03080b7003e048c090815b02fe137c910816682ff103c209817115b5059e0b8842082b70cbc26888070036187434e815b081e037498b88970ee2060455a81671545056e26f8489091605fa090c4bb02420374267815b08a6081c207841315b6105c58284950ee20d9c2628605115e0a7416a9576840f1aec34e84df2cca11f4277877106ce06ac03483530775056e25d815b0a3a13142098b04824312ec090840f0d8a502c245802702ff197c56e4123803e02dc03080070246081c910817e852f0c3c05d90b1085617e20bfc847115a0fb40bf840f08262b6c5828495098a18d20bfc8530ff60fb424088492126211c4568297053e1504345857b0492091c52e8a87058e13143a980130c0a038412580df02fd15ee20b88f915011506555824714e50a7e42987fb1092424c2b384c505090a5e25d830f017642c41fe85c32c460aac5818aaf0492059453642078246214c3fd88492126211c3f088ad003e02dc030800701ba081c96781a70d3a14f498b94df03020b5414b420789760fb42408207053e104c20b8b010a824cec582429f87020a7a29ec417048e29d2215c30f03ca02ec29d43fd83ca139a14fc3ed0976220c43084ed0c7d048e42987fb1092424c00f80b700c212ec0038123100e0fb424080dd0c3e06743b8822f0b46064c0d2807f0b86588c5858aaf15be1314053840f050b0a143e8968f29bd0a1653a87d51581048e42987fb1092424c14284d1065e006c422861d0d961b443b488150f3e037444b8771080e0b2c091846529be40342078ab4850b214c3fd8847115a0fb4240820706160374267861f25c20674117931f07a21d040ec813d016a03a4125829f02ea10ac14286730cb1081e34f8ab0803f0184003801f040e1eac2bd801e840f007c05b80611566001c42388ad24422b4c9928323102e1d420cfc34115a1067606e92fe803f02dc0308007159e122c00f819d033e2b320cec00700c202dc00f8ab3159e122c25d933b09be2b4c207861d040d007e5598acf108e22b48238ad310961e34424801f159a069c31687710d3a23bc562401fa12612ec422861d0ed2007c0ce8ad0816f1e2405b419f8826137a090c4df09ba122426286c4816f048405b80610976001c0cf841308d614720cfc0070bea067c2a0877906ba1bf20cfc4bb00ca1a640cf851d081e1b1418e940b07fa162228ec4df09ba131429e419f950a565c77e8a86824302dc030800702421eac2bd8121816e018425d8007159e122c0cf81210c51067e25d819f159a1de4209835d264a135a0cfc4bb0243001c032932509b502de03084bb000e212442990930ff602dc09084ed0492067c36486d708f222341238a5d150e09e428e46d78d921634536419f816e) (ReplayFast.packedGroup 6 0x318417f829e89af12eca05884921261a4434e818504f2135c973824316fd135e18e84c5019a2fea0c2c1851739102625d823914fa1024a1596b488131024a0544b7973a091c62f44ab897608e444c8bf6878f05944064379847a092454b4367847a092462f4349860245fc478434383ca144212ad433021b00740038367021a095425d82970686150425d84830d221ad414b8aab153e104c47b847915110d0e25d84830d221a9c14b83411559095608684c509760954659841311ee505c60c884701ba423c1238bb1068631fc8998aa684ab12ec1a08cb509160a7ca0582ff108e2ec41bc8aa708363062086c31d098a12ec17e95e52aee0a7c29287f30ff2181423e84830912423c456881f2d82505c34e810d1b36356c34486b115e242449d88417019212dc8fd951f16f6097c12187e917ed0436af287f3115a5b0434e84c5063a12ec17e852508fa0d2425d84c52bca1fe440f82fd0fe622b4b6094170fea1f6c18e85250912120c3fd829f1aba1624b5a8af30e12049c08682550cba589a086d5770a9e1c8c09a90910e121adc0868889111e1fac93a84ab078e08e43064367803a12ec00383670906502c42987fb2bca1a4435986ad0d4e0a5c55784bb281621248498301005e1cd42e385d10cee21f4465877c86cf0c7426284bb06ce135c2098d9d144632cc18080cb096257942e385d12aee1fcc3fa88ad21265b0439a8af10a9e19b4848878689af0d9c207831d09ae145c65b8c9b0b12595c5d8458981760c3c2c4451786ce103c18e84c509760bf4af295770a4a1fcc3fa8605211e22b484996c10a2e17146af85f519fe44cc57a45f58b422fec34e847d15ea050c094812704862dfc16284b7011e3b6c8aa81dc8b8b12c497385c312be2f7228bc31d01760c3c28b8d5f018212d457a813d27620324343451785fa12c4a7385c307b2195432b820d0e2a168c93e8f3689af0c74262877309ae32dc0658cb489af0c7426284bb05fa0a7cabb8da10c0a4f8c2584367863a131425d966509ba5af42a7884910a6424c3fd95e5130632dc18080cb0fa21cdc360873486c30c74a43419f858246220b9c1491881048635a92d2803b001c00e819f267234dc24184bb1a8a104c26b884b0f5e212440d8847105e423c0b98ad311360444aa9935505a63374064917f0fde352c5ec83130b9e048410180fb027a02841f1824509522d7422c869d2c5d048600e819f000e4ce45698d451a6e12ec44d82d322fe352c189872502e6120caa98cdd0826135c423908f26aa03243f7884b0f1a1ddc28b859b03da0482101c4832ba1067e00e80070406131425d819f08260af4241829709ae2acc19dd513108d0af656488bf19a5080e00e8007098a12ec0cf84130406120c14b84d7108e22b447e8a8d01ba1fbc53b879b057a0cec0c788012c5d0af606e87ef14ee1ddc98d92e9048a14dc53185fd03da144212cc1990112074a101c413098a12ec56483292d56505c47b879310221a744238c390192181484790ef2b2a2f3c0858f33048a2d5a0cfcacd052e34c20c2d2e718c505d69738bf6803b12ec0038203003a4ce40ba848309b6211c42488ad212612ec0cf818517b24b9c3738d4a830b12ec14b9079030a2aca0cfc4830d320d8421786f10b861cdc169889b2dd105d699c8d37159205d45e7819f19a644cc3db8341212659e20cfc32b0dce34d497387d5113e103caf48d1703da168406e861f0c561f240d291fb080e0f9c0dd94fa82eb12ec34c8cd30b8a554a00ec203000e4ce425d817306ce120c14b84db151a2124193825921264a9434e86b50c0a2acc00e8a7725ce067a00eca8d064e0c3c05d801d014e0b0c12b94fd0bea036c06b80e7057a05d433f88408beb101c0759159027a507415d401d8c6220245508305018200bc00e85c30b4656e4106436789762b2461c8367179e0d0469a92e70836227a1b3c3670b8b02ec18784891a2e1626060813d020212d402a804f25b512d606d8401811603aa1b3c0bb061e30e426d81fd109603243d780eb0f4e04f2101c4bb000e100499c964909b60d9c10184b515a612ec26d884921262f649738d4b108e423c9aa80c92aa6337444d83150222212c3d7812f01f615ee42c861f262618ac20391fb03da010ca7d86b0896b12ec0039649052e12d456742f982420be40f5822f01b21dea25ac4bb052e136c424909314ee4b9c5688847115a20ec302907915660cac353884b0f1a1bbc33486b101ba4c4c20391fb0f9253ec1f34203908e22b434c837904065ba21b3c4bb2672136c4249093108e22b48478d371a662b241b3933b0a9607c49738cd3031e34d4a5982f905a110869738a74880312ec00393392c92136c42388ad02e61004564841b1871100614b8a8d29fe2b3a1b3cd3315922f3c99d90ef19a50a5e194889a82e72b4c621801f1a6d00b66218ad3003f0c9444d401986020c7477e89730e921fd4456909300325b02003c02d000e488400f8173052e12d401687890556100421683670a2a131425e83330fe61fd43fc908f2126207c210818709ba15ec573456b882a137a28ac40115da33dc277c4c7289d12d600380270059100618e831b15d90f9e0f582e9027a1f2406c8054852f001c01683e70d36201c9268623052d0f9e003802d02e6007c15583e703ca02ec187820f0b861454221934f06ce))))) (q (q (q (ReplayFast.packedGroup 6 0x5cc0a9955b2c92067c26184db10961ebc424881b108e20bc847810d037209e439f84130512173c15e8ab3159e044cafb86ab01f6116442c84a926090af600e955b09761cfc00396490986136c423908f0512104c08f811126aa50d406484ab048a1bb4a2581030496064498b428994ee50d45de427982a605cc12ac2570212512c8c482c1069906e63b4883c833f001c00e817302a604345e78517057a34c412b8245033e2d5a0b9c153021a007439384bb000e0c2c0b984c30906136c424909303720cb412b82d3058619ac3618663067e01ec8c7811d2ad60a2413c866904aa139439892e7233a172c5e942d3800e00740b984830976130c26d8849212606e40aa84d714ee0f14169889a89af1de425d92e721b609521e2cbd722fe2f4a0dcc4bb037105ce5648bcf1a6a131c97387d5060e45fc44f88a9081e34c4847881f1a2e44cc26b944319a5054e086801d09761444261848309b6211c3f0815302e62b3453b824514c608ec54680dd034e147434e8ab3262e044ca2f4173803a134c25d810d0a22130c24184db1092054c0b9884b0f5e206c423882f211e007c9aa80c908b630f420983c488b7044424184c3034e18b422d440581f6080a1e2c4bb003e044424184c3187a2e5c10185cf01f6216405083e3078a12a4202835b08ad07f6189858082e7054c25d85110986120c26d88492126043400e8173280606e6378876325ce554c53b4173897606e40fe41538a22007425d800702e60c4c3b490d10bca0bd4a608153023e0b2ca3e84aa82e712ec28884c30906136c4249093108e1f84086801d0c3605cc3b59445233a526c3b081fd0ec60c5434e84d882e7130c24184db1092424c423882f02e6216c06e81a70222116e203869d06b6116a288c10d003a001c6478ac9179e144469a8517057a34c41228b570a3a08ec61c451d81ba063c98b451786262b2425d87692636434429b82f502a65924aa98cd28a23131c9738757113e22a4698908f103e44cc26b94ef19a5135e25d964909b50436a19810c891f059484f90cc85e31c9c19790a103ca0c2441192a701aa014c9be827c857b12ec15e84131a610436086801d000e0bc496780bb0976130c24184db10961ebc0fe848f0372216407d94810957309400f8ab2891f07f405d84c30906136c4249093061e115412a8173060a1cdc3b585c3041e0bbca4d42f199a62b241908cd309762b2408782f10b12345a086d43302190956620801f15a105561968896821b0434967801c821b00740038155061e043425d81fd0b0253bc0dc41fd9542007c60941b98976130c24184db1092424c0dc801f18821d5c61e41b9959a5784568410d817612ec261848309b6212c3c687af02e6216407d8203159e0434083c1070d6105ce261848309b62124849885b003e304c0b98c3e82ab30e464781b915921b0c19684c702aa142c69a87571a6106e656496491a6602ec25d84c703fa136c06488491096424c3d793030f9a34d2086c6690d261a04377869d0361041e2f985e103723f040da401d821a007425d8007020e095424784c30906136c4238853211e1fecb708a8711f22b0a247cbfd05fe1f0c68083330fe6423c9fe8af68813120c29242eb85fe0bf45dd4255a8660fb425d82550986120c44d852505fa2ac212accb92dce0952083c10d003a12ec00382eb020e1024261848309b6211c424908f21265b84543856704ae090c0cf8a6e881312ec5fe96e705fe1e9404e942b1b45041e003801d021a0bac25d84090986120c26d88471092423c84996e1091e0cac5438567048629bc1238b05020e2164072857a820f0414a188106891f2a1c11c8a9c88130bac5fe8cb90f4a5b9c20482ff0976120404e87f50ff2368c849881f25ce505c6d286e71b3d102611c8c6485d712ec17584c30906136c423908f2dc21024a498225153a08f4537440985d612ec261848309b6211c84796e11092424c204869908f2123a204c2eb0976130c24184db108e423cb7088530ff62ac417cc24f09010bae05d96e70f4a0954a258cb884ab0bf425d8525091216246b0419d89b6214c3fd87c0821b007425d819d0906502c42490930d221ad4353829704aa043417582f9048e4b9c20b8ac129aa2afa17cc4bb09061a4435a829714e90bae00e819d0976120ca0588530ff614740868257003a09540ce830b0976120ca0588530ff61a44353869d052e0c7420482eb095629c41958279245e0be42cd44ab86660c0454244098976502c42388ad11fa2a04175c2eb29aa2a0a175d42b063a13140a7419d84aa043400e831d098a12ec00382eb033a10243f987f9115a207cb6087532816505c36f860508fa5be2204c51d098a2fdc5e09417108e423c255419d863a131425d84090fe61fd43fc908f115a424c40f96c10ea6502c34e860508fa122c28894d509ae06740c2451199fa44cc38844d784722f04255d13314f9102625d851d17821f445fd94d50f965ad4348419d8f160672175c10d003a001c175810d003a001c204848b0a22091c39c440984ae0c2c25584b7065648bc25d869109ae1a742cd827905f31ddc34582c328e90bae18584bb05f21fd43fc9093103e502c245851125ce1024084944b2b261a5c1754409a856368217cc40905f2122c28e8511a8562fe217cc30b063a12ec952860509ae1c94a6a82f9173a) (q (ReplayFast.packedGroup 6 0x363c0038d7f090612745768111033e053c67b419f86421aac893414f9afe095465788811a5903360668341019a0064003801d029e120c0ba81ad04aa5ab4214819f27e2044c55b41ad835a2ba44078aa4835b55044408caa833f5404aa08cf282eb2b1caa08d28829f126c6bd8ae3274a0ca46768255194a348caf282fd0fe655dc8478605028a03240a7841b18a1053e19587c90af5033600e8019097a12740668aea824341e40898120819b001c00e8d7d090604443ca8329211e449c3f986a70d6a363467a942b195a57946954019800e007400c8d7f0042211c84780cd1a59006600c801d029e05d4a6a819f09061a4435386b504aa33ca0cfc01902ea53540a7801d000e35ec14f82ff2d5a2fa20bac14f003a001c1a081750906008434888530d4e1fecaf28caa82eb32946bd82fd053d006600e800702ea00646bf8021030b211c84780cdadc22bb200cc175003a001c00c80cd003a001c0c28483052e1a4435a942b156d061618e84c51afa2b8c180944f285633b2066c007003a18c4066829700422a9442987fb2bc9033618e84c513f635f46528ae30602579425885252aee1c243f987f90b6a122409388ad103e151cb6084dd0ce219b42a7877d23e1006618e84c50032120c34886a7019a363200ccd7d003235ea0bac01d1a5a053e00e80071a460a5c563412395d60524574410d891616f204ec1bb092e0d1204cc2d70c3a1fc42f286a50ca5007625d8007003a043404c809d024606143fa87f92126207c01081750ff2207c3fa90930fe607f425d8021029e2bd20c2c007003a043404c809d024612ec0c284c30042211c424908f21265b840cf955b0ece078c86d947f03dd067e25d8563082613b41429403035906160c2872d0ece436c0cf4185830a1f4413c84b728060d242638ab884f308e413c41e3890215020c2cd9d048e2fea0bac4ed02e9048e3b584bb29360bd4a22947f062a048c3f987f50ff2423c849881f0042061411c8a7d27fa2f02091c4bb0246008444d8849212606b43e884208247048c3e88bc1047230a20d6ca850472078a0cfc7910902048caad8bb104723062091cbfb0472318a04ec099021a007400385210aa2048c25d84c30906136c423908f2dc2214c3fd884921264b3c04e819e8247154425d8521259e048c3f987f50ff2424c40f82d3029f423c26984bb026a131c9fe84dd282e136c67d840f1b3a11f419686c31ab61c84b11966f0eca0f5c334880b1f82107cb1a81ac82470d9c3c88481055a048ca0b84c7029d048e6ce87d102450ab625d884921260ab4169caf109da2bd2156c8492126211c84784bb27fa1384091810b09da32dc3358cfe833f2a5c2768a9a813b12ec261848309b6211c84796e11092424c18c823d090202741a482411605027604e84ed1556524c53440218986008204eca6d29262aba04cc10d003a12ec0038099013a067c261848309b6211c429908f0fc21fecb70815305a60ab429e884d0956147419b82470492297219bca81048629a2169ca83048e2c020cfc4bb02a6067c2458337098e0c6caa9852505a60bfc5e08bf70a3a092458c433795e2091c53e42d38a4a0bfc5ce827984822fda0cfcbf9048e366a0a9c3130ed2186c1af90d10ec2198403680d38aba196204ec3130e4e12ec22a809d0986120c26d88471092214c84787e10fb61fecb7080d3055a0f140a9845506f22a2c52f80bb2926216454480fb09020b6cb138669020d034e3938b0101a6054e0f2832f02a5034e1208a98813b12ec967879101a60274578814f84822a4a04ec48b098e554c04e82fd06ce048c1208c291832524c5954123882e32cca498b7a81a7366c1208c608133043400e84bb000e034c261848309b6211c4248853211e1f8484987fb2dc2067c2aa82ad029e078c86d82790ef202640914279a5ce090c560851d14d9053e18c8239029d067e25d84830986136c423908f2dc22124849819f0ef2436c1698319118609e420980cb1601067e18784830986136c423908f2dc22124849819f0cca0b4a069c10d003a001c06983370ef2436c3c8834d09b2104c5fb823918bd0d361a68bf8866f001c00e810d01a612ec231848b066e1d3428580cb269e131cb4043378c36134c19683370022225c36984e501ba4c4c0a5822f23f6101c9a08199263a165c0d285370a72138a272c4bb0f221c0c2638a93047229f2231cda117f22bcc2e9831b269d034e96780bb0f22139406984d9082636742318af089b323cc1808c6304823672069c0bb09ca122c96787910976034c26c840f0a16032c263858915ad142e57a955319fd136624584df11e6211c180908f0e862bd2069c61b09a60cb406983370022195436984d889cb4b3c3c88da115e60c04263944f22fe33f46cd832d01a6142c30d86550da61b3426cc8e30469135e160951689572a5c1238a70878b130c24184db108e423cb7088530ff61f8418c823d048202742408a6905aa2aac8379493082d0d3611c8c6085a750cc469419f8906130c26d8847211e5b8442987fb0fc20c6411e8481033e027406582d514da2abca49906f1581067e24184c309b6211c84796e1033e2c1a15ec4c301390ab618b875529bd0a2630a802a84f32c0c20988c2833f130c24184db063223720b9c76b0c3a1f5c8ce94ac82a7143c31682ad034d043625d8007003a) (ReplayFast.packedGroup 6 0x3460918b9e80b3317411c8bf48087016419582fd07aa0c6c39282770eee0ccc3fa87db06264ba498d8681051619a429b8043029a052c2db825104ba09b407d813d016a034213bc27700b1013618992ed009909de28e846b11022de46c9824517e9016602c888107aa09dc47f8c5c84ef0f5447f82e08247090413b405980b2319c1238b9e80b3016417188e10c42048c358405985fa0f5418d872506661fdc3d782e306ba238439d86210bfa14e490e805921aa1f141fb42e391020b861208d92835b2a5417087f303590b7657d880f15dd0b4e17682ad85e6096c05c42a78ed24f8401c855d2af100e616b803927c10a7e2bf8332850b319c13bc23917fd08ce06e94d283df09d419a41e38492090459641b583ce4b6a0d6d35906660c6454a419daa2a4b9a0c2c4110af2191a0bfc32b031e0b1404395f282f316542f4865a82eb05dc420416187524af20aac6752bc902663b480988293429c137414585da05fa081d03720ba0e6478d409da0063cf41ed901480b31c9c47086d50871004e0608055252e0092003c01900f60274009801d000e040c24184c32ab605140a48155289602ec21486ab02c212740cf845914f620dc17f805882c30c5caa9852505fe29ea0aac483158e053c694414999a22adca45891705fe03ec16e8bbe820733b4691831715c6131ca2782ff289602ec5f4409d80f6004c00e80070616040c2618483013a110c0a4840d15d6513c48b842d01f64ffa0a4ccf505c62ada081cd7d19da348c571874d060213ba03dc07b00320c4c2c0801d0026001c0818483028a052463e8aa51956053e0cf849d2aa505260a484431102120455b8ae90fe6094c3f0906e82932b1c66888051a51040e6768ae3194a348c08784c705fa1c22066c52b02c101ee0098007003a01ec2418103013a110c06641458226044455b410398fa2a9446a8cac819b120c261888105fa4afc292409d89aa2b1a03dcd7d19da2b8c6528305021e131c3848d22802f12f4b114013802e095400940498ed20b5c11984fb03c5004e00b80190e4e0074003804900262b8c5638aeb257e2b9c01088492126061c1208a7b04ee2a42009c01704ae0c2c00c8007013a1b0c3358663058601ec08e918f0026552c33f81b0813b131c0248019003a001c04e9403019903f61528102819b052484787f3108e008425e966b11660c6c289409d9afa348c2128d7a8093005c0aa8018802f006400e809d0626033400b8aa5158e2b9c2c08ae900921fdc3c681450a3a069c07e8a64828b2b1c1208a90820f134c05d810710b2048c21b82a6802f006404e83130b02001c00e8019013a033400b8111028a127424184c3029e069c28e869d224e116418d882f1a4e34a45aa88930d5d053e003801d00320274066801702921ee43d7814f02ea22040d68247175d05d66938577186d053e05d840510b10526b70966327f10516003801d0032027406680170042211c429908f0ff606140a28aa5158e01262408049048e11e453d4145800e007400c809d019a005c0108847211e053c003801d003202740668017108e423c9aa80c9105e116a00bcd2315c632946bc831b098e12043f9908f028a032400b8123020e2fa41228b6d0482147462841238d021a4c0da40cd90ea006204ec019003a001c04e80cd0246001c00e8019013a033401088471092423c8498175030a061c0a48ac714f609043048a9082930084423908f00320074a01814e819b35f46918ae3194a35e425e83010636131c086870908ce091c0a285251af62fa4064847d0912049c36180bb061e03046a68547027a19a47e080170d0e06c42c8808b095d027600c801d000e02740668123897a4afcb3588811959033624184c30042211c8478175019a1b0c3b593e1029e2a945488ac7060a0672066c175019a048c0a496e1191902766be8d2315c6329425e8301063605e426385251af61224361876b233a353430786150139048e0918aa483c71854151418595ce5b84693417595d65b84695414fadc2007c61b40cd9a525b845744019803200740038d7f1a5a0334576851511020bfc657943317e5033600c801d000e35fc69680cd15da220412a8cae819b34b424184c31b2206142a640198032033400e8007029e05d2090c483098a0c8c35a8121093a4fd20a7c483098a00740f1814f093a07bc142829f02422adca80944b048e02ec5df429f95ce54046784285954a540463e41efaa72220455b41759af2348c6768ae3063a1314a27824105f60bfc17e824918a22fa46528b6d01760f1a066c019019a07bc0ba801d029e095400e81ad003a0a145528111234a52d434e8607182e091c12484790b1a2c5a142c01d110257943f98241115a2a44b6084790d3a29ec2c6824514c906b657388811951053e24184c5158e349c0888795052e52d43dc849d0c0a181c4198457029e30da0bac1ef019a00740ba8255035907be003801d1a4600646bc80cd0482314423c824717d1078e14b802106762ada066c01d0032131400380cd093a12f495f8d8b1afa04443ca8483296a1ee430286071066316422b814f86b615d2066c01d00320334241829700422b9c575884921262b1c18e96230c6e4a92066c01d003213140038d7d15c635e41948d2306020904123944f18a209245f48ced2be22db200cc01d019a006425e8d910682))) (q (ReplayFast.packedGroup 6 0x2aa416e81b500bd034602d80991a4a1d2c61d8d3925fa22dc3dd88b50f1e181c69d877725d2170caa094b527620614697810b0192034204cc0990482306c10384732bc9026665d8da72bca203c3f981c11b25016e02d8099123234fa04cc91918da09046d5405b80b634fc083803880b700e405d805b0072041c57f405b80b6369c1208c6880b7016c01c81b510b2017e08380550846204c08c843d05b1016e01c885901f6127c0838d98809300ac02d9582808717b402482830d26010a024c6810505010e11a8177168900e601c830d0086072c0248043007206e4069956914fd012602180490eda00e4186937a8093017c0248cd51a762b2c0d6806da74a34fa024c05f159634ec0218039009234fcaa08d2f00da1ac42f280990d9e0cd2036c6950d06026202fc0d30472017ca3082ff00720ccc0a687f3115a4a140aa88ad250a1d2c17f81530071017e17f80390086067c41e804328c200e43b4833315fe34243f9944f021e1f84260861f01ba03fc970875923f606041e7816705360a54113805f00da1a741288666833f06e4636415587022bba0a9c38105c503fe30f863881a7095401c409982ee4c7c07f818880ff17ac3b482d70ae60f4c17286150ebe1574328405981aa4d0201cc043068200e403f804318022f0c5d98bd114fe05540a98c04807301fc189804301320164110803901a6563a0adccbd274a3302069c31302b600e63b4861d0072034c9f0405980b2067a110c3491595067e04c8c91167208f460d4059835a067c02c8d3b047231a20d6c1530085026603f8313008602640d6822119823244640832315510886021807f062602640d6815b860608840ad830304420a9c565856505b90a9e2ea95410aca33e2110cd3f15fe36bc68488050aca0b8a0d6c2cb0ed200e415380e702cd056e69d814d95f6424468240998132324411c8c1a8133010c03f82cb01324c6c97486930d021764015858f029a4c64912865881330c0c03f80430ed20264391805918d22bec1108d04813334fc11c8c6c80b30c0c03f8059157606b4565405980fe010c2ea954119aa159402c407f86be2f44648807f16b20564021834d01321b9c02682d11a762b2c1b3815b06261d7409b87c91e62184c30c81f903e6192c28443679a7e5504697435f80860d3404c835f180a01fc373831d17660bf4168829f14fd0d7e17f8043069a026403f86e705a2590c1a48243053e2e1a1a6c34d17a201fc61d823716b10d5e121823916590d361a6834100850d261218a6680ff01fc3c1804280ff010c0268349058a168ca1b807e86930d24021834d159634ecaa085651a5d0d361a48043069a2bec554880f0aca2bba1a6c34900860d3460d8c69101e159462e434d869a08e4600434d8086550411c856517e90d260218875033f31b469f82391809010e021819f1a7109661628258830731b46848183170d0cde344828b892e13e20cfc19f00862f420fec0d701b602bc0fe8024840f3174aa08c68833f067c0218acb066e081c66a8d3f2a020a2a1a2d5231a7d0cee08894b4866f010c0cf8d3f159632441038cd5051f11fc69785d5055634ea103c043033e34fc10382ab051d074e0c782c52c5e039c0e9428f86261c9447f828583ba21ba103cacb1a5e1e543dd88b72a8234ec26683290ea24bf4122869d187616345ac419f80862f44142820700862b2c11d8c3b033e06bc692419f8b9e010c66a955b1a760a2c0878321090e50d4b1e819f0f6e03ec254841f093a512c34b881b088e0284ac3428b870234ba142c255040f048c0218bd100862b2c19b8cd5021e32443968285040e34ec86b869b24a24ba498d811f1dd20a2c1478f88840f335418188051a5e13441978253064204d431681a701ba081c118869d0fca077c37084a50fa50a160218284866f010c1428043048a14745ac4285847630ea068c7451a31010e0688af901a20a14681804317fe36ac191c2ff21210a160688af904aa03440218dab063a32ec24080d1008636ac14287f3211e1e542538d9280870a140688043035e3602142c0d105090bb624284871ac907f61ab83ee835f134c06e958c81a3010c3928313048e2fac4378a7f01a230141918bc305da3004aa081ae81a3091c189804317d629fc43780fb0e4a03440d7c1dd17e9034624f8c01035e03420eec4cf017a21a2091c31310de02f439283c909a610d2021c12315f2048c5ff82ff008607f46d581dd2122340a0eec043024607f46d5833703ba0a1219bcbff197636ac26682ff05eb1c24085888107f6364a091c2470246301417a8bc314fe0c8e18e9091021e53a412082d5296a1ee45cf860504671f94119829485eb091c0918c05008629fc176c4cd04822e7c0ee8bb305fa22043848bf504ef042c1fd41dd84ae1a2c161845f28e9048e0fe80438246010c57c4123848e048a0a6c2cb009a0772091ca7f00870534091956902461ddc1ea804305fe522c41e827685c736648488cf884ef23fc6584123808609dc0a680430246069c34e824717862ecc171948b05aa4aba171c38117e90b861708c5c829b010c0a6827797fe32ec17f948b0702364a0a6c043048e09545d9404387aa099402182cb029a1ddc44092e926360a2cae6902911fe54f467c414d8086053418d82fd06661fcc3f081a70d3a17046818247178505361428123848e) (q (ReplayFast.packedGroup 6 0x8842418007098609549bb8aaf199a0444b708297296a1ee424e86051066115cb30835b177208e420380dd00f509560038113044209546668ab129161d1c1754255800e02f4089822104aa5504ae38cc884ab02f4ae38aae8227044c18284bd0906001c26184db1092424c39b814f8b861c12016c4830986136c42987fb05f200b2089c00705ae095416b8007035e112c16b807f000e02f40898ad1059a053a089c2d700fe001c05e84c305fa22045838a9b06320acc240849d0fe620bc08982cd158101fe03f800685af001c16e937705c2001c17182dd26ee02f409082d719b62b441958111296a18141f3931285af048400382e30a860b749bb826509060bf4440836115822a1416b82430a910b8e16e800726ee0b8416e800726ee02f424184c305c6310456883270222226c3ca849d0f72423c8c587af1066211c68f845709be0e2409842e385ba001c9bb88811536598411c8a8485bb0b7416f82e19a96220458542df85be2b44aa08d4685bf22044078b0685bb001c16cc0bd2b8d06c62f7953503610b5e2a185a3031e0b140ea82190efe4702166c32d02a6004215ec5a3033d05f6269827303fa4914313817c844f089c54b42b5a60e188c15a42b386320af2065c301097a131c06585b921b9044e243811285370cac984422985fa4bba0a4c47d029107be27f81ee82ff13fc0bf41b586360a6a066c07b183502b605681b4816708a4059403d807a0332156c2e92bd10aae97394b3113d032e25e80ca854f16840d241f386264ba42ef81f285370ca41928c4284ab4c4412a42778ed618749f086b904ed0a3ea088736837b12b40de428582b20612139c4270509053e69a8d47029e336a0f5c31b05fe141a05cc14b01710366195827281ab1c9c19790a10612143c18481e5017e02c4147820f0a76036401240a585660292058c1eb01aa02c206cc0d905590a561c4905485270794219416b811a05aa13dd49504f50a3e0f2830926f907f61e481fc850b1c9c269840a8507347c20a8d42803b0f5400e42778cae19642c5806a84eb186c32c42558ed60f24375861b09a61d849f480db08061ae42be806b0ca1093616f830b050908ce4268292819718f4321856e80f708845448c13063601ec065823326ee308425e889b183202f4126847d091230541a8956529121a34999867d0bb600aa126c22100f62a249bb8c21063608fe263840c8467032c110807b1512304c18d8c1d0466306444d84bd1842091c34490ad172508ce1108c13183a08fc1198c22847f088403d8727048e05545c94233951211b403d40cb84422a2460984c70636307c0658c2106261c94245807b10de03ec48b81dd1831089e20a8a8e829f0444245814e84435bec003421983aa157ca65411382261aac22c4217a7b20004025c04b07d50856244856a840f08e41208c0882db0b1c0b6954483c71af4adb41cb882a4fda0e0c4c3062e0c0425e8408837304d40878215027e086410b87e2836302fc2f786a10a3506b6129831f2c2a48da0a9c6d30d9a01ac0a9419f8ed61b0c8ce871d0c1e18540dd4193829608b20c2c00d25e60d1a0bed43b0db6178a0adc49706a2056c89b41678b864b0a0adc3cb07ea55ec27c415583ba504a0a9c3f507e20d543cb40d38292034a0a6c077080d05260a48397020505261c8839d073e3c220a2c32d0d8657cc0d840ef9e36596c1c58f0e81a75bc478c4043824a3dc201cc0390e8e010a068c2ed27aa365204cd5891a31017e6d58249170d016e17781e90569014602881e318ce08f45c14051987634e411f8b588087010ca1980388087010c0288c91007211e45658cd500b61fb41478d3e80b700e423c8cd515964b3c1a240518086016c01c87ed017621640f284e700a210ac0be847928c20c44858805f01322aa4660810f29d252d484887b90c0a0b541194099807202ec0f284e702ae216407d82fd04a609a43ed95aa80db03740d5822e80bf1fb4a3081e519022aec68482fd03ea0ccc44081930fe633e43f495e9049a051202dc03900860794273815708f2518405d885901f6016c02f88130cd203440ad8aa880bf4b3c01c405b8622320417e833301a21fd433487db102609a4128850e8087010c02f8cd500b600e41f984551a7601b4565405b8086017c61d8d3919aa00e4565810f00b615441d38d3e80b72b2c66a8d3b068a3354648831f007202ec42c80fb159658f4697810f04a603bc460827500b61eb484787e1027e086414a405f8086017c640809900720fcc22a815b0291026660d82411975017e01c809907e6010c04c803905fa154402f888105560b8a04cc0990072010ca2d85ed01762164358820d01f6034a04cc05f0086026401c80ef28b6220424082e10fe61fdc46087e10f5e053402d40ef8be61a4c358405b8176216407d81b501de133c02d8054829b1a7413a85c11a11016e211807d2baa11ea021c03900b60fcc0214149807217b405d885908aa204c554820d01f6590c069404380b600e42f680bb10b211540214107863614a424040439026083402880430599034e334815701a30bf40a4833280b7016c565805b00bf2be41208a9480b7017c02d80d1187634e430394b5021604441fd8d2e81a3016c02f80d119760bf426682f481a313341208c1b05fa2204384827705c1017e0688acb01a2016c01c80bb10b2) (ReplayFast.packedGroup 6 0x53c017412f824600640038d41017a025401785c30b9a2f54052c30f2161015e091801900ae0294097807f00ad04be1f08d34814b048c00c82d900af029409781230032015c0918019017a00c442c80fb042e05620c2c123003202f442c8777059602542b4931a82b3131409180191592334c27587cf23061224344828b1a2d029609781230032088400380a500ae089405e80b10626013406185f110b21a2489480550516177c12c80871f8200ac0ac849310a20ddc8fc41599a622f3c5ab8d1702b210540c240a5803a048c00c80070eee025401d8057842e34d201dc0bd01620a4410981f326364ba442c8545033619a421f843d020a015402b803a812b048c00c848b091259240258d1c807741147a083e91eb6025401d80a5031904be01881230032001ca9c812f19b6044c559954103623362097c4830062048c00c8221000e04bc05880bd044a06c45688acd009a1a2442c80fb00aa0964531828b158a1054042911b09bd06c60918019017a001c0888949234a52d434e8605005a056c141412f806254e42418221003a048c00c800704261ddc16f931b25d24d240f98313009a19a42a2819b016202f44378055087a10fc02b8f411fa60fa4822803b0a5a13ca018c0070062048c00c807f040e34da018c031024635140d88cdd0246006405e812f097a048c45f8ad28363048c0188d450e5a006400380bd044a4c945698bd90e66149c6a4815b1a4100c6091801900620b646a540318062048c00c80bd1a8a04be20a918b1a4100c60918019006202f46a58cdd10b203ec9928ad30f9e080c2448d3700963482018c1b10442048c00c8007017a352c69b8859022603ec5ec804d025e3524364803103a62d72018c03117b104be18181231a8a001c19586e50916557c3bb884910964c6c3ed87af0f1a19a409786ef04da1ba4085869d04a211bc5ae41b182462b4c0918019017a352c42c80fb040501ee3bb81f2806306a4142402d862644a42ef80bd10b2040408285f1018602c41ba918b080e057ca68802b06d256d200fc12309ed001e00f8123005a2a74262807b000e02f4546824f05f21fe440f803100fe0b645498a9b0096148c2064031800e085c8c58a93044e4fda016c01f0442001c0168aa104822aac03f8217154d00b601683270062031e18280070e0a06c42e18483005d00c600f8007042e00c403f82d915e900c60638241000e00c458140c7800e2b4416c80318e8e08ca016c01f0442048c558800700622c2c25e8217005900c6003801f02461d1c543823915a500b60168af6803f007c0638031097a06d2018c007042e031c00f807b024602f48c5822b18c630e462395c705f212240188c5e845701ec03f8881129230f420a8c34836b001c10b832900f6226c05e8c3923160bf4623848906c1031e091801f00f6031c63c84bd098e001c0da8c43005a103463284890096313a063c01f024601ec003953f18862204632401f803e031c110822b097a0a5c3968325000e1c140d89661042e170c8cf828f191d08ae063801f044212f414b822b000e085c1348c8e845712f414b832503630c1425e8007017a1c1410b918b0b8600bc25884891a2d007e00f80c7064a088403f812d897a001c0918705042e170c65c84b11a6d007e06384bd064a088400f84bd000e048c38285c3025a12c410b8d36825b048c64c8241198d031e0638007017a0b6403f812d2cc2085c11c8bfa825b0f8409640c7818e08ac0d88007042e09e412087471b3909a61208cb28363131c11080071102044424194b50c0e08e40d88747176908ae003822b042e001c6988d350e8e08ec5e7422b800e02f426382972c820444241849d0f7252d441986050c0e115c0d8835b10b2101c08081fc825b571c69a40c7800e048c063807f05b20f846d240c78442001c09180c7025a08ac10b8cb88457001c05e812305f21fe440f8215842e048c6cf918b042a3582096c1231a9654fc69b40c7800e02f4091812d1102331c06384152316328a096c007017a131c0918d4b10b2007cb208111090603ec24e87b9211e1ebc4198847025a115c26f918b07123482086c4bd098a04320fdd55318f5031e18d893e81670cbc05e830f067203041fe81e521620414937822b01664b42010c4bd09860bf400384830042504c063840d109203ec16d87db212609a4afd8736824707ec09180068407120c383820283f7134c003872704e602f438281fd21e21bac92283b303f509de3bc835c84ab158415d40af8b420ef41a88497089a0eec03980af226e0f34ad6420781ba160a0e0c2e72dd906ee30f80ff01ba5b7a0d8c11118e2350c0d880fb2826081a0d8c3b91a85050689b8351092e0f2c0dd9672822702fc2fb8311216101fe00384830226088412a807f097a02f40d88aa10222554c44d801f028231ec18a807b019218741f382308363001c05e81130906130c03f84bd09b621248498847211e095411081c12dc2536cb118a9f0cd2170c19691c125860fc41aa84b30796054c2c282890ec901fe12a807f022608840038aaf192e0acc664876b04ee06c403d823917710acea45849f05f611a212ac1130442120c2618255097a136c423908f05662a843ca8c988567120c26184bd09b6211c847822106025b841b08ab084ab044c110800704aa2a8464c8c972a824ddc64a42558226)))) (q (q (ReplayFast.packedGroup 6 0x1b743b980171f590a0614088c70c7a191483d43158caa196c30d877281ab0b9ca8340b381aa02ca189c87b004e4562188c0cd029222041724007800e5212068c00701a10266003809880a3001c028405f800e017a186c00706ad060e00381828073001c01c4303800e0cf217dc00728f10be6003964285eb001cb0b42ed800e4f9a175c00728c10ba60038b9e85cb001c54a42e3800e31aa170c0071b510b7e0038dac85bb001c6c242d9800e360a16bc00718550b560038cee85a3001c67142cd800e3352159c0071a0d0ab60038d08853b001c5fa429b800e356214bc00715dd0a3e0038d768517001c6974285800e3652141c0071b2509e60038d9684db001c6cc4269800e2b6212fc00715c909660038aba84a3001c554424f800e2b2a11fc00715f508ce0038af88463001c692422b800e3462113c0071a7108860038d3a842b001c5d94213800e329a104c0071961080e0038c9083f7001c65f41f3800e33020f5c007178507960038c0283a7001c53f41cb800e2faa0dfc00717a106f60038c00836b001c59c41b1800e2c6a0d5c00714cd06360038b48830f001c5ac4185800e2e120b4c007170d057e0038b6e82b7001c5c14159800e10620a7c00718a505360038c5c8297001c6334149800e30ea0a0c00718d104be0038d80825b001c6d34123800e2bf2090c0071acd044e0038d3e821b001c57f4103800e36aa080c0071b0d034e0038db08197001c6d740c7800e31b2061c007180902be0038d68814b001c6a7409f800e2f7a04ac007197501fe0d5818880fb133418d810f212244cc16a956c80f717a40b4405783ca580c858404f8cb2195c1e7829c809b001c69e404b813e052c118403b8e521cac015403185ca49e2017c3f908b900b62ad829a8043034c0a4802102060e54821402187425aba00fc00717a2527c648401d842205348754019861e013c029820880230cb40084017aa36001e0038123003202f401081230032088400f801709061224017801d005a091c659804b1939007600381230032088400f802f002e120c2458489003a00c405e80b10672041402a8401154632840658c9c806302f410b8c9b066e32d2016cbb100962eb200eccb90096328a00bc02d002e00bc00f82210a8200bc00e801f044200ec01884bd048e331201dc01700760074017801f04422ed40658bb8802f00ec00e8123003202f400380b1003e088419c83fd044a0304052810500aa49bc2e18191002e08bc25e8605155e53d4643403b803a007c1108123199a12f403d801d005e048c003822507da015a00ec123003202f400380b1003e0884392831310b20b6406185f1020a040403e801d0e0a54fc1e485df037a057c55381f3005604843bb825f153d0076091801900fa0b640038221003e00bc02682ff212200741238c82803b13140918019016202f442c8055020a03ec18985f105b2007401d81990eee44a42ef80870d4619ec1dc404d898a048c00c80bd10b203ec089801d14e6013442f8ba8809b0b6408980b1017a216402a804d024600ec3bb82590d7d01f6003812300320b64089802f003e08846638247177501ee110801f233e00bc0918ab1098e0c6c2924017805e007c110940b1092424c00b8aaf2aa6321a02bc02f003e08840918ab1047e3332018c02f003e08840f58247155500be00f82210246006402b801f044200c464b84bd024632642628019017a001c26d88471092423c456909300f62eac8cf8187005e324c2e1807f2912323c9618aa10846129c097407b844a07ec5504031803e088409180190062015e2418489191e012c64540318442007c091801905b22a8400381130e5a326401881b1042e323a018c12300320b6400e87770076061200fc01f005b048c00c8007017a0086103918b0375007e0918019042e00c401095e50ff2207c18e81230032007c05e8057018e462c5818af503962b7a010c1230032085c00f812300ae00c4585807d00422bda00fc1230032085c0918019000e00c400f805705fa5b9c03e95e52aee1fcc30288ad25aa1a7405e88590202030c058812302be00b403d407d82462c141238a8680af00c417e81230032001c263831b26b251743f980c92b1602f4075805703ea01c402a886f05ca0ab202bc1230032015c00382070246006402b82d900620c6c4408221025a369202bc1230032085c01882fd26b21fcc45684c700ae4b5434e95770c0a0eac44081230032001c03e8095082e032c0168cfe812b01f40918019017a00c417e93590fe622b4263805725aa1a74abb86050636001ca2e80c90e12042c85b819b02820004371840680fb048c00c80bd00620bf49ac87f3115a131c02b92d50d3a55dc30280070636517406487f9103e1c2408583ab1102088403e841719fa557c20a918b22f901f618d8f3305a20a7a02bc123003202f401882fd26b21fe440f8881042900c60868057060a00c425e81230032001c0a7847d090612240588095015e345c562807d0b861cdc44f908f094e15b4667407d884602f48e083f125860d541e5941b06de227c03e81bf0e6904be00081230032001c2b695950a965034669810b0dc65522086c057060a00c4086872d02460064097814f0906122405e818d02b605620c6c123003202f400380b10672041402a840102b3085c68b414f8062015c18281230032) (q (ReplayFast.packedGroup 6 0x684171414f829e08e402242778246522c13c426f83a6213c14e4213909e08220f9c7b304ed077e16282bc83970e8c18a4173823e3e220afc69d28bd055e1ba86f2828307ac0de93a50185046e091810f056501e6a6e811a808b08c402282d8805f00bc03c4103819607cc33780d281e340fc82883071e41036678a82e11e3d01be0b98140808b072c022806f05aa50cc18b83010e42084c3378253066602a408187f30942055c3f381df09cd01be02281cb00de0364a49814f047a057a037c0f1042619bc05d83010dca12043fa87db21260ce41dd80fb00dd03c618d825e80df57ec137404580720b7200cc04501e201bc00c41c5838a071c077413186ea04c21c3c1d304720b921c2c22105164a140894383825e00442e681bf053a522c0e9437f85de56fc018437b86f6161a002c3a500090df61cc800486ef0e6c0024375891a00121b0c39500090d761c980048107020c0024357873e00121aac48500090cd61c68004863f0e240024311870e0012186c38500090c1e1c1800485e30dfc00242e186fa0012168c3a1000903b619680ec82e31ecc0b842b1811e0cd2154c0392d21003e01d800e83df14340f7417f8a1a05fa14fc329053d06e618f81b8853700ec158422b872200120d0c1a1019906c618682e9047a06c20c2c3a90309002e01b800b056e0b9c2d641b78eee1dcc318822a836702340448024825704a40db81b31f15049eb52829b024e04ac770429b9ede3d7c0948edc804300841e18004852b3e5c31e8fa085071044002426987ba52a2122c5e700d600ecb10422b8e5a0252042c085000903be1e080ef000904fe101828b052a044a090c3671e6e0f6479c40af877e0d8400240a58f6a050a04fc4c90d4e121c97a4005800a08aa004c5dd0c1e195a002c03902420c041348245000a002405794ed0846002405780050daa13441ae80390ef2124c00a8470800b0b4418b8009015e00e4090830104d2537c08783ab29161fcc3fa849b0536423c849813f2c4603242e18705014a24949738011013e186c98880bb041a0c540028406801300e4090830104d20024122d48b0535002613484cd0072048418e8301066655dc3f987f50c0a423c01a90932762032493680a5097e00244929623013e00442e180bb041a1954002c00501d508ce264835484530c740044227899a1c3210fd0150c8a407a0d0c2e502e605044408789029905ce172826502920c440a6815d097e085c0a7414b82ca096a097c301060e06fa081c229214e247a04ac0390246040c0088039009a0254097814b02e6511417180a7076505ce01c8185047a090c171817303c9052e09780390566013406994e9211e1fcc087831700720ccca8094b505fe09e430281e52a3a2102097c03905660b7c09793a501a504be86d8039009a0b8c11c943303c9025601c804d03f60bf41598253021e0c5c008812f09021c2404a87f3094a087c171412f807201340fd82fd056642440694103802200e402682b3021e040c16f876b01a6424403e94b505fa0bfc0fd81e50436029c3ac82e2820700e4159804d00221b943b9809505c60ecc01c804d05661b943b9809505c6043c18b810329160eac1998279094a1fcc10f861b015a094c98f81fb03b20ce2081c03905fa50cc0fd40958072025417e82ff03f60bc41a24095821e0c5c1d5833309821fcc00d87e10d3a517c07f4011846604bc04a822705fa004420b9091020504be01c812f0296025411382fd280a522c141412f844e08cc04a82fd0022105c18b825303721c841ab4095812a50cc1198357044e0c0401c8011082e537c1d587f509365bec84982ed2c4504b619781a1032500460968095044e0bf41198039002222042788282825b04bca15812c825f00e41704011844e0c6c0088103053e041c0a5401186ae004401c877504660914097812c848b089c008835704660c0408184cd048a1a74a45845305050046113803904660dd4154801105860254229888105050dd6119835700720c04a45828306ba11d43bc42e185c21b943bc8233025f089c180948b26b20a0c3f987f506ba423c84981032b2a042c097810928960dd407483b0825f0254337815d227e12fc2e18705025d0dd616084a700a10a56a9c82cc81df03bc1ba829506ee3c421a4c63706910f1625f92e70ffa06f21dec21525ce084a1ddc305227e1cdc33784bf05b10476415826102390ee60e994b501850ed612894b503e50ece11c81e48753013412482e08747163c2d9439d861e582a1cbc4bf09610e2e391872101a5002617f80090665037e09b80df03b105d60bc81748703169c9ab4379842e08c2143c5370e35096e184825b0cfe0a1a1bbc375070e3c921bac0ef052a0e741c28f12852b0e841cf829481db03b415b40ef81de596c1d1838d20950dbe19f91bc86c30d8441c853f07690da6266963886cf400480883db1e750d8641c8361072a0df478943619e120e24817435f85d60524192824e86af00e417043558d4e091618e968482b7056c1248245037d08ee11d81bf04820ba21a8c21501860a74a9c81ea869b013412082e2847708ec12381488693190c8394347890e1b621a2c03903c90d0627d9562867b06ac8d88168866f40843984273846207f613981fd0dd50cd62d281da864f00e43bc415b830e06c4123815a864714cc29c865a802f) (ReplayFast.packedGroup 6 0x23c1bb838127221c5c10881c48007013c00780bf0e0a5984a09801100c2077417b800309cd018617d811f1f3a18f43228fab1f4a03141fe81cf2721005e1e484cf0489003e027800f042e5bec09f400f80c604bc0278123001e0184008824703a64244061400f846e013c1ea81a90c62085c17d811f002e1b942d195350ffe179c7ce8fa502b2209c431837b05a20c441ae8ee31f2a003c7c8412383d6048c11c82d6824705b4030c061040e005a027c063009e048c0b0818504b20ab40f580cb2822091c16b8061002106160b08123009e03640e9838700c205b6123801081b3018c097909101b2034a0b0c063024604bc166823102da0584008416d80c6048c0df824f026a0b340878113025e013c01c838b00c2168ca9a81490cb21ffc9c281e10c0a05dc0b68203035a189434e828b092606e2091c123009e00e40a082c702ca0c2412d817501760ff4a6785c91189058606c92f68283093c08982cd040604fc40b84ea8247018c180812304be0b5484881008247018c180804f012e12fc07880610b4654d432c87ff0b861814091814102c215bc156416180c6043c25883b4828312c41284123858e21da078c30102820042069c0c325ce0402065c1eb25ce0b52027c017099e025c03181230022032c09780d3009e053c1c3833301e21fcc061841b05d1032e04b806303e2011425f81810196043411f82590d52018c180833301b21fcc39b88ad0b86147c3a740cb80c606041808039012e0ccc3f987f50fee22b484987af0e6e536c2e186690cae0c5430285a525f60ab40658103021e0dd42474123824607c4022816103030b341108113274a093a0b0c09700c60c040a0d0ab1249048e06982470281034e03182cd0442044c127823102c206fa027c0390c3e013c970407d8eb206c2031c039009a048c069806303f600bc03e9091056501f603e803900c607ec0698123009a06040c287730c9a041c17141858f12060601c8063023707ec026802f04ed01f601c806301a6004401c81fb005e048c0268241057a140c0c240638072013403e806300220614a4982470689018e01c807d268600e4026807d01a6048ca1582df2a8209e432694330072018a03ec03901a6025401c82b30246013408d807d296a0d340c086f4828305040e9401780720bec08f80168373168c143953482f745641b5840682c70be418d8319062e0b94972825882b704ac12a85a8825716c400090ba824b094c0dc40f1a5ce036416682290559036645587fb113e423ca6f811329d2093a066c20528665052060c1e9010e00da04bc2f505f2093a049c4230125020e05d80c100f60d62037c0fb0671019e087824e80cb0b8c03780cc80c7079411c82e280bb01ac0cb821880870c2c7784041801200fe1448840807b001c03282ea8067033411c8214805f0bf4182804c805319541408010801b056c0084001801a00041419014801b16742cc8326800b06f433783448003071c0e882830a6a14cc29785310b3e16740d4800d008200bc000802901b200142eb87bf10aa450c01e8033035216742cf8533050607440e38535001a00bc00080290a620364020852f000a175c3df8855228600f43e390f9060e3db41c6803e807b3c147f2902b1ed601743c0829106ca112ca2980f10cba1aac01e4029805e000414181d10a66215c0148f051ed604947c54029805e0d6c000847d050614bc2cf84fb006600a402182dc80530a0c29a81d10a6601040068519035200a2019c02f000214d414181d1001a14bc2988f1d1e3e3b740fb8267071a058a017c535050607442998041001a071c297859f0b3a13fc28c81a9006600bc78e80298bae1f1c87c8028805f00cc017837d1fce417c2eb87bf10aa025c83083ff1ea6018c8b082910aae418c8c0822a806700bc81a90391e0a3f942eb81f70f7e215404b903b07fe3d448b08557207e13d4095402f805e40d47828335205500be017837d060e4122017cf0f05e23c62000c535050607442998041001a071c297859f0b3a14640d48001000a175c3e390f90932112c01480050bae1efc8a18f052056020c1b24029871a0d3a002c389207100062ce859f00520004002402988c21262002c535050607442998041001a071c297859f0a3206a40178431005200147f48feb0c6e16fa002c857000a3e64770817b05c100161ad847d01f615c401980050f0a04ca019c0331eaa41b42a990d3026e3cfa019c06703ee16fcb8e8033069241d42328f46871b16742cc852f050600e41ea8391071a0bb21c8c0390ef241c21c6c0bb11c50e2682683071e390a0e2cc80110a6614bc8e0859f05061674118824700890d961b285591dde0c1c7f24377811e567a1b3c6cf0d090c7e1b3831f06c20d7477f43679ff63bec1bb900e863f3bdc1688ffe85c33e6c1b08f8e84d30b2c0b940d981b2413c78f830720790106006965100823c1206cc0d920620c7c78540d986c20362090c36704d2048216ed05f209a5a6c7cc422b8456411483283611e4d08ae115904106ae3c32115c22b06fa3c8a0ecc1d911ae092c11140ab8156512a11bc23b002106c60d88149037e08dc0c342d98602536c39b86690b860ebc0bb8641046a19542c5877281f303e4a19829c81f307c407c8239029903e612b832b01ba1e0c07f861f268206648fd81d90446092c07c8632857b))) (q (q (ReplayFast.packedGroup 6 0x44c0078033029200d405685e90bba0ce4024808900a900d61278039009a001416280130b4606fc02e823125ce227c847821d028d00ce0c786990431006e3c4800480270014a9a876b00061e2400295350ed6168c0148605001e00740018013052e132400295350ed600742d180290c0a018c180957680274bec45b88b90f761fec00281632dc2120407c8208801f093c089833b0515001e8c883b72b8500160098631000e0254002824f04420b34007801b28665beca2581bf046202842e992e7097e227c45288a7211e1ebc40e9133286a128c14583e507c601d41b081308037004c00380050c620254101801b097e09ca00dc005000e004c1668253007200bc007824f064204d41108631012a1c843fe92b9113e03ec3f087e70672045414c81bf05161a740f084d100360522009c003000f004c0038005007201341108773037e00cc449889f25ce08c405e96fb040619bc89f85c30cb652242b881568067001412780130226133419480390ee60884026908f115a0e1497d86050cae19642e185712762050c064810b0066080c00f847d2b0a0dd2019c005049e004c089908f2762032445692fb0c0a0ca41c280390ee6196401985ae803f19bc810913e8027001c0028039009a06fc1108013029200d4101866f0c36093c01c804d065a238414596410f6e424c9758231017a054c00f8764806b06fc01c804d2df60c2ca258109008608c48ee91e7040212fc2e984fd11c200a4146828b0ae219a4243833680270cb430e80590026080c12b966d28964c8411780b50c66066407e8024802700e40b8828b0c3a06fc026866f00264bac11880bd02a6006c00fc167227d004e132824f0222132c01c804d025e227c452908f0fba050c9aa82db019209ac990801e800f001c0028039049e088434c943300ca0ce419280fb2c7a53b41454007a866001401c804d049e0884089820306521334337809f0516598405682312c26227c847803502860dcc0858012800b001400e8007007218c404a8061068a0bfc01e40618c62025401c943303f600bc01ec4f104ed001e002801d060200f40fe805f097e018413792cf000e522c142815d28660822003c301000e0ccc3fa9093047e1ff4a19825080c30c0497388ab0ff60ccc9ac824305d6001c3c181aa80bf097ca45828e809f437c0828338807b001400e84d10e4e108c25c8301007a0ccc3fa90930fe61f8430d81fd29da4c7c1e880550672032c027814f04be006c07f810f02bd013e002801d29da0c0401e83330fea424c0fe84d10e4e108c25c83d10c364c7c02a8339019601f44608039097e0f140549623077a19a42e181ef0395001601c874b00c61dcc00286590cb618142e18301063a0cccabb87f50936525a002c0050e96018c18080390ee6000c18e83330fe61fd484788ad2126013c9d892fb0192181432b84070b8614bc09c914d0e6e03ac33484bf027604dc05e80bb051a0c0a027c74b00c60c0411f8233052d0016002874b000600e43b9864d006650cc0d84033800623041b383a2800b1d2c00180390ee6193415e806306020c7400b90ab0009005e11e81ab020e06d2002c00300721dcc32682bd0472018c2cc858f000a12fc02280170e09001600180390ee6193415e823900c6536c16c800500650076001801d02d2013c06e832b00be187c86f82430185017e00e805e809f00740b4823d018d0076031810d06020074a45826c803b0074031830105f242ac00180630072013c10b81010f1212fc08194da809f018c126943301a50076001801d018e011e1208010803b03743c1836d0022091c061401583a60eac0f5400f80ce0b32001c003002a003c03e4015801e000c006400f8072005400787750022000c00e80510492037421582cd049e06040a0810f1f12047ca8e807e803b00e402880dd085610bc149875b25fd00560018014801f000cb3080150b12021400780bb03e200740238045059e0274191967e808f000c00780150eb25384031943302820b241808fe3047a060c16b909105c9007605d80ad27463c0411182c8801f162405d80ad001e4e8c02a8338802b018c0d5818d030e1be40b4400f81ce02ec001800f041a192c203807325020ce2007c0030102598405d8047013602440398407115e5444325833901f620a4220847d246a04cc3d88014800700e40018775001e02ec00e80dd07fa03fc9c883530541007600180390eea06dc007806100c6029c0a083010b46025c198801d00f6013c2d1871701ce0c7a03dc08f015e008438b83ac80c359842c48082809f039c010401d817601ecb3080ad0b460d4c0758083011206cc19988710fe622b400e870b0dfe09840bb91fb09c5007605680bb01d606ccb3083530106075400a81ff01e60ce200ac6550242181412f92fb0201003e01c80030eea06dc2d1800f002a0aa4185804f0662007432a86170c221a3c0c5401d82d600e4325932d0b9200ec00e86010562076c1e785bb011209c406b827c809f0c2c2d1803901ba187c0d280e123f64e1406f82af027a06241699675049500560078003036e00e43ba80630282013c0e9810d04b2097c1c3819d016e005414b404f80c6036415681eb04520b52007c03900061dd40db80bd21e25bec3bf800f00c2013c0a04061840e06ea027c21706a208e401982d7018e053423f82e4801f) (ReplayFast.packedGroup 6 0xc01982fb023e12640688f9f0c6e3e82019c005064e0f7a016c00500020744047815a8043001c01580190016001400081d1011e16a4095802c800f002c00c81d10042023400280110066001c11d403380160064010808d0066045c364802b02a258ba019c02100160014a0e8fcf04ba03dc019832b046d00ce005801903a2008415b86f70e021112010c021001600640e880030f660bec0b940218032164c0008005002200e43ba823b025a0cbc01086fb2b690086005801903a21bec019800500721dd43d9811f05f602242c98001006a092c01e87a900423e1a01ed44b04c500d617982e7000a0044af6812d047500ce002803905761dd419687b3056e003e12e8fce80170014005800d001600140078050803f0014028400f844a0022005c009003e0d0c00f80bb061e00240078001058a030410792c9000a00e40a28775018a00cc00581488067018c00280110482068200fc01f0057001411b401f8012003c000817f00d9003e0028011001e007c11d4027807200aa00fc00f0012001401c801f03e60064013802b83ca09bc0df4027800a00e4004801f03e60c9c2b880110002009c0d182c1005601341018221068e0a2a015c00502d9009e195822d03da0a8a00fc0090656003c2b880050072009c0008031003e0d0422787a90325007e002801100c61734193802b1e56091c002801100c6173412782030442044c00f86030652133409480a48063018c09780c3037e07d40e9402b800a004416084d72046042c31b85cd0771009e0078019800a0032007c009000a02ec471800f065642f41a188a0801f02ec0048005001e0064a4985b1096a02ac0ec4019800a00e4004800f03e6018c0f8801100ca09041278203022600bc1b482170089003e0028011007250cc0328241049e0a2c110832500de58f2004c0050022003c00c832700120bec13494330475002600c8005064e003c001801104761c9c18780bb11c6016c273820f02aa001401c80090eb605940e6800b00c9006600187b3001e001417d811f00a2169c00c801b80361c5438c8fa280373e243898f8280330014008809906aa09040a6400f8006006c00c801d0a5e003a00ec0030f66047c17d800500720074012c70505d900860028f891e5a1c4c00681f91f06169c1aa829c803b3ea438a8f868037001401c842f01660d8c215875a8033001419380030032004c000800c80330014193800305f6047c7c4800d000207340078f7d1f520e0c0fb8344802f0bec009c32f0569003e002803906821ea4096400ba04a086c7f14009800a00e446791c6800b002c00480330026003c00280e5061e1484001966101b6005c00c801b05e60bbc00e87170e161bfc077802122b20ffc15f8029023a028cb588371067e391a00ec005001e004c019800b01ca0c3c2908003002e0064004801d22b202bc077843b0279007600d8005001e004c019800b01ca0c3c2908003002e00640648009006e548434e833c8037003c019800b01ca0c3c10780cd09cd006629085a10b2a1c54327841d02f60304107401780660014290800303c605d2005c00908a200ca004c033000a006c0ba800b0066001400d8025010200241278113051604442c4809909d1002600780330012001400d80250056004c01c801d002e0af2005c02b0066004c00780050d92002c3258019004e1c5c0188035023211da01ac02b000a1b24019803505e60bbc0f382bf022e2144029928a806b00ac00286c90066083c10580e3071e485a018c30f0065009e15d80370232045c029820f0062009a00cc0711115002e0078009002600ac00286c9006600d4005807126be00a4ad9830f0176139c1bf80d503ce0ae442880190739002e01580050d92006c019800f0576046408b8053007a028c0148031001500f601580050d92162c33c40358066001400d87150e2e00a40eb80a28037006c015c033000a148400140258ed605e402040098066001401280030ed600240bc80cf0d0a00fa012c033000a0b0c0b78035007a022c0218033000a0b0c12b94a5015a009401581770d1e1af4130402b800a168401982c304ae529418480290bba021c15d96b1231e52740154043807a022c009800f2c9e222c073951e807b00d40198005058605bc12b94a50066003c002836f012201c415d86c70d7a08d201ac033000a0b0c0b7800f006a02448de8071243500d6002951d00660b0c12b94a5092a075c11a4033801e004c0d8402785ce070413f82b68027004c01380048027001400982a70375004e0078759002603fc0cd800525ca018c2e1803302c6007418081e300d642acb1184bf053e097a019c00525ca044c127801301fe066c03181e3014601ac0df82ab0461004e0098649000a1c3c38a87190b4203fc152819b001e078c07a831300d611248af81270a020d5c1868f1680270d2c06e80ff033600140f1832b0c96016438587170332012c29c80550891003e0198783007a001401982c500861b1c0cb82bb0216003c01a8063003a058c00985c30bde50b4113825f072e0942021c0050066004c01e81e3014500f6007803500c60c04002801d0066058c01c83330fe60e1c20d942b057900d600281df0065003e0078033800a168c001876b04e9006e0f18004801f00140078257058a553a007c005049e0b1400985a300360a2c08881e3033e)) (q (ReplayFast.packedGroup 5 0xe4007800100060894003400b8002002400380050022002c0018063048208940d0400b80160004003800500220034145811302220e9c1128148801b0004001400b80020024086829704a254e412c824f00720024003800500260042000c00100161ecc0048039023500060038001001200140088039001a093c009c225001f090415e400d800e002c3d98005002200e4006802f001e004c14596410f6e424c97b817d0461004e0028046801f001c00080bb061e0cb400480050072004c00781a08027001c00080bb061e0cb400280390292003e02780b300ad003600587b30012084c101400b8002001401c81f3000e02ec18780090022089409e806501f60904110824f2c760a2a000c00900020014008800b05960c9c10f400b800e4b3c3d98007000a004401c835f069a002c18080f102fa017a005c005002200e41a687210012093c0a482cd040600bc0924009a866001e00280070b8600e40124007800e002c01580dd000a00e400483410f5200340019103065602e2006c0bd000d00263828007801600e400285ff00120004008804d049e08c43ba8113025e12fc003907e801700ac0008005007218b40d785ff005100260048005002200e411d824703ca074c097800b002a132ca02829c801700140088247001200e40f98026801300140088003001a08ec123818f0061001e31d856e8003004c003800f0002158400280030032002c00b800909a212440494017800a0064193801700260bec13440198026000c003800f0392071c2d387b310f60bec08f80191f01005e00980070ac2003c000803b000a004401c80030036005c11d8191065e00742ff85fb016207b413d4017800e003c0e18013038e0c2c03c801b000600040028011064e3e2400b823a8037001c2b0801300064b3c8758077001e070c0e38001000a02ec27380d508020bbc14d814b0b51006676f83350035004e0078007031e0014008823b001e001c0ca81c3000a00e418780bb09ce200c0f3805510dd003e0038561000a007c00785ab08560032007c01f000e1584002803900d2003c006830f0176004c059805700461d7a009c01f000a00341128002801f0014034801f0072069c3ba400b8b6200042d44009800a1ecc1938012800f0024003800b01ce003c3f7801e801f002c0078007000a073c01c80e9061e05f4401400f801e002c0e781d10002001c00180c109cd003e00581cf011e074400380050256003c001803709cd003e00080050016023c2d4855b0a0a0744019849901a20064016800f01d90066002801105f6047c14a4007801600140088039000e008400c8001011e16a4282855b0682) (ReplayFast.packedGroup 1 0x2000c0038225000200340898063000a093c0048203060a13340058011029258e41bc400d8002001400180090022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43684 : (runProg 6 (evenMask 217) (s43684,get4 s43684 0) p43684).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h28 h64 h72 h76 h78 h80 h88 h103 h104 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u78 (R u72 Z805 72) 78) 80)
  have u96 := (R u80 (R u78 (R u72 Z817 72) 78) 80)
  have u112 := (R u80 (R u78 (R u72 Z818 72) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s43684 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,(R Z7692 u28 28),(R u1 Z3 1)⟩,⟨Z1131,(R Z4602 u112 112),Z1131,Z1131⟩,⟨(R u103 Z2023 103),(R Z5500 u112 112),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2785,(R Z6128 u28 28),Z2785,Z2785⟩⟩,⟨⟨Z141,Z3847,Z7844,Z141⟩,⟨Z1350,(R Z5218 u79 79),Z1350,Z1350⟩,⟨Z2248,(R Z5593 u112 112),Z2248,Z2248⟩,⟨(R u106 Z2978 106),Z6536,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),(R Z4247 u79 79),(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨(R u29 Z1504 29),(R Z5307 u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2509 113),Z5697,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3086,(R (R Z6838 u28 28) u64 64),Z3086,Z3086⟩⟩,⟨⟨Z936,Z4435,Z936,Z936⟩,⟨Z1821,Z5407,Z1821,Z1821⟩,⟨Z2650,(R Z5807 u112 112),Z2650,Z2650⟩,⟨Z3320,(R Z7344 u28 28),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3689,(R Z7725 u28 28),(R u65 Z28 65)⟩,⟨Z1161,(R Z4676 u112 112),Z1161,Z1161⟩,⟨(R Z2107 u42 42),Z5519,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u103 Z2827 103),(R Z6204 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z247,Z3874,Z247,Z247⟩,⟨Z1388,(R (R Z5236 u79 79) u96 96),Z1388,Z1388⟩,⟨(R u45 Z2301 45),Z5615,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3002,(R Z6600 u64 64),Z3002,Z3002⟩⟩,⟨⟨(R Z562 u76 76),Z4297,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1565 29),Z5327,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2526 49),(R Z5716 u96 96),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6861 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z984,(R Z4495 u112 112),Z984,Z984⟩,⟨Z1837,Z5427,Z1837,Z1837⟩,⟨Z2671,Z5860,Z2671,Z2671⟩,⟨Z3373,Z7379,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,(R (R Z7747 u64 64) u104 104),(R u1 Z45 1)⟩,⟨(R u24 Z1210 24),(R Z4703 u112 112),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z5540 u96 96),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u24 Z2853 24),(R Z6360 u28 28),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4194 u79 79),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1441,(R Z5256 u79 79),Z1441,Z1441⟩,⟨Z2382,(R Z5646 u112 112),Z2382,Z2382⟩,⟨Z3031,Z6664,Z3031,Z3031⟩⟩,⟨⟨(R Z746 u16 16),Z4346,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5352 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2558 113),(R Z5747 u96 96),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R Z3205 u110 110),(R Z7021 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z1018,(R (R Z4535 u96 96) u112 112),Z1018,Z1018⟩,⟨(R Z1869 u104 104),Z5448,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2731,Z5968,Z2731,Z2731⟩,⟨Z3489,(R Z7531 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3795,(R Z7799 u104 104),(R u1 Z99 1)⟩,⟨(R u93 Z1299 93),(R Z5195 u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2220,Z5574,Z2220,Z2220⟩,⟨(R u113 Z2921 113),Z6428,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4216 u79 79),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1477 29),(R Z5276 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5666,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3050,(R Z6771 u104 104),Z3050,Z3050⟩⟩,⟨⟨Z907,Z4382,Z907,Z907⟩,⟨(R Z1788 u39 39),Z5376,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2605 113),Z5778,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3260,(R Z7207 u104 104),Z3260,Z3260⟩⟩,⟨⟨(R u29 Z1044 29),Z4566,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1945,Z5469,Z1945,Z1945⟩,⟨Z2769,Z6048,Z2769,Z2769⟩,⟨Z3572,(R Z7582 u28 28),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3641,(R Z7699 u28 28),(R u1 Z8 1)⟩,⟨(R Z1142 u88 88),Z4607,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5504,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2802,Z6144,Z2802,Z2802⟩⟩,⟨⟨(R u72 Z173 72),Z3853,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1356,(R Z5222 u79 79),Z1356,Z1356⟩,⟨(R u12 Z2260 12),Z5597,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u106 Z2984 106),Z6552,(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),(R Z4252 u79 79),(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,⟨(R u93 Z1531 93),(R Z5311 u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2513 113),(R Z5701 u112 112),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3090,Z6842,Z3090,Z3090⟩⟩,⟨⟨Z959,(R Z4450 u112 112),Z959,Z959⟩,⟨Z1825,Z5412,Z1825,Z1825⟩,⟨Z2654,Z5811,Z2654,Z2654⟩,⟨Z3328,(R (R Z7352 u28 28) u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3703,(R (R Z7732 u28 28) u64 64),(R u65 Z32 65)⟩,⟨Z1193,Z4683,Z1193,Z1193⟩,⟨(R u109 Z2121 109),Z5526,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2831,Z6228,Z2831,Z2831⟩⟩,⟨⟨(R Z272 u14 14),Z3878,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1396,(R (R Z5242 u79 79) u112 112),Z1396,Z1396⟩,⟨(R u45 Z2306 45),Z5621,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3006,(R Z6616 u104 104),Z3006,Z3006⟩⟩,⟨⟨(R u12 Z574 12),Z4308,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1569 29),Z5331,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2530 49),(R Z5722 u96 96),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6876,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z989,Z4506,Z989,Z989⟩,⟨Z1847,Z5431,Z1847,Z1847⟩,⟨Z2675,(R Z5864 u112 112),Z2675,Z2675⟩,⟨Z3385,(R Z7391 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R Z7769 u104 104),(R u65 Z65 65)⟩,⟨(R u24 Z1219 24),(R Z4708 u112 112),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R (R u106 Z2188 106) u110 110),Z5547,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨Z2867,Z6376,Z2867,Z2867⟩⟩,⟨⟨Z300,(R Z4200 u79 79),Z300,Z300⟩,⟨(R (R Z1460 u76 76) u96 96),(R (R Z5262 u79 79) u96 96),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u45 Z2394 45),Z5650,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3035,Z6680,Z3035,Z3035⟩⟩,⟨⟨Z830,(R Z4352 u112 112),Z830,Z830⟩,⟨(R Z1734 u42 42),(R Z5358 u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2577 49),(R Z5751 u96 96),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R Z3209 u110 110),(R Z7099 u104 104),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z1025,(R Z4542 u96 96),Z1025,Z1025⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5452,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2743,Z5992,Z2743,Z2743⟩,⟨Z3496,(R Z7542 u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3813,(R Z7804 u104 104),(R u1 Z103 1)⟩,⟨(R Z1328 u28 28),(R Z5204 u79 79),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2225,(R Z5578 u112 112),Z2225,Z2225⟩,⟨Z2946,Z6444,Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4231 u79 79),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1486 93),(R Z5282 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2493 49),Z5670,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3055,Z6799,Z3055,Z3055⟩⟩,⟨⟨Z922,Z4387,Z922,Z922⟩,⟨(R u103 Z1797 103),Z5380,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2615 113),(R Z5782 u112 112),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3292,(R (R Z7247 u28 28) u64 64),Z3292,Z3292⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4571 u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1957,Z5475,Z1957,Z1957⟩,⟨Z2773,Z6068,Z2773,Z2773⟩,⟨Z3591,(R Z7607 u104 104),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3647,(R (R Z7707 u28 28) u104 104),(R u65 Z19 65)⟩,⟨(R Z1147 u88 88),Z4614,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2042,Z5509,Z2042,Z2042⟩,⟨(R u103 Z2816 103),Z6160,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z191 u76 76),Z3857,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1360,(R Z5226 u79 79),Z1360,Z1360⟩,⟨(R u106 Z2270 106),(R (R Z5603 u96 96) u112 112),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u106 Z2988 106),(R Z6568 u64 64),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R u12 Z519 12),(R Z4272 u96 96),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1535 93),Z5315,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2517 113),Z5706,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3094,Z6849,Z3094,Z3094⟩⟩,⟨⟨Z968,(R Z4470 u96 96),Z968,Z968⟩,⟨Z1829,Z5417,Z1829,Z1829⟩,⟨Z2662,Z5816,Z2662,Z2662⟩,⟨Z3339,(R Z7361 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3718,Z7738,(R u1 Z37 1)⟩,⟨(R Z1198 u88 88),Z4691,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u106 Z2166 106),Z5530,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2840,Z6256,Z2840,Z2840⟩⟩,⟨⟨(R u78 Z282 78),Z3882,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1404,(R Z5246 u79 79),Z1404,Z1404⟩,⟨(R u109 Z2320 109),(R Z5638 u112 112),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3015,Z6632,Z3015,Z3015⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4318,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5337,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u113 Z2550 113),(R Z5739 u96 96),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3179 u64 64),(R Z6948 u28 28),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u24 Z995 24),(R Z4516 u96 96),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1854,Z5437,Z1854,Z1854⟩,⟨Z2679,(R Z5868 u112 112),Z2679,Z2679⟩,⟨Z3437,(R Z7493 u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R Z7774 u104 104),(R u65 Z69 65)⟩,⟨Z1254,Z4722,Z1254,Z1254⟩,⟨Z2199,Z5553,Z2199,Z2199⟩,⟨(R Z2887 u104 104),Z6392,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4206 u79 79),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R (R Z1465 u76 76) u96 96),(R (R Z5266 u79 79) u96 96),(R (R Z1465 u76 76) u96 96),(R (R Z1465 u76 76) u96 96)⟩,⟨(R u109 Z2420 109),(R Z5654 u96 96),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3042,Z6696,Z3042,Z3042⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4362,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u106 Z1749 106),Z5362,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2587 49),Z5757,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R Z3234 u64 64),(R Z7129 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1035,(R Z4547 u96 96),Z1035,Z1035⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5459 u96 96) u112 112),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2751,Z6008,Z2751,Z2751⟩,⟨Z3505,Z7546,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3821,(R (R Z7811 u64 64) u104 104),(R u65 Z117 65)⟩,⟨Z1335,(R Z5208 u79 79),Z1335,Z1335⟩,⟨Z2236,Z5582,Z2236,Z2236⟩,⟨Z2964,(R (R Z6504 u28 28) u104 104),Z2964,Z2964⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4236 u79 79) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1492 93),(R Z5299 u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2497 49),Z5676,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R (R Z3077 u28 28) u64 64),Z6811,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z927,(R Z4403 u112 112),Z927,Z927⟩,⟨(R u103 Z1808 103),Z5386,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2628,Z5786,Z2628,Z2628⟩,⟨(R Z3312 u96 96),(R Z7267 u104 104),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨Z1095,Z4579,Z1095,Z1095⟩,⟨(R (R Z1974 u104 104) u110 110),Z5479,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z2777,Z6084,Z2777,Z2777⟩,⟨Z3613,Z7615,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3671,(R Z7716 u28 28),(R u65 Z24 65)⟩,⟨(R u24 Z1154 24),Z4619,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R Z2054 u8 8) u39 39),Z5515,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2820,Z6184,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z226 65),Z3864,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1383 u28 28),(R Z5232 u79 79),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z5607 u96 96),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u106 Z2992 106),Z6584,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z558,Z4280,Z558,Z558⟩,⟨(R u29 Z1555 29),Z5321,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2522,(R (R Z5712 u96 96) u112 112),Z2522,Z2522⟩,⟨Z3098,(R Z6856 u104 104),Z3098,Z3098⟩⟩,⟨⟨Z979,Z4490,Z979,Z979⟩,⟨Z1833,Z5421,Z1833,Z1833⟩,⟨Z2667,(R Z5856 u112 112),Z2667,Z2667⟩,⟨Z3353,(R Z7372 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3729,(R Z7743 u104 104),(R u1 Z41 1)⟩,⟨(R u24 Z1203 24),(R Z4698 u112 112),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u106 Z2176 106),(R Z5536 u96 96),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2846,Z6280,Z2846,Z2846⟩⟩,⟨⟨(R u72 Z286 72),Z3886,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1409,(R Z5252 u79 79),Z1409,Z1409⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z5642,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨Z3026,Z6648,Z3026,Z3026⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4331,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5347 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2554 113),(R (R Z5743 u96 96) u112 112),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3183,(R (R Z6984 u28 28) u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u24 Z1002 24),(R Z4520 u96 96),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1864,Z5441,Z1864,Z1864⟩,⟨(R u113 Z2713 113),Z5872,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3463,(R Z7516 u28 28),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3771,(R Z7781 u64 64),(R u1 Z89 1)⟩,⟨(R u93 Z1286 93),Z4731,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2212,Z5557,Z2212,Z2212⟩,⟨(R (R Z2891 u88 88) u104 104),Z6412,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4211 u79 79) u96 96),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1472 29),(R (R Z5272 u79 79) u112 112),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2457 u16 16),(R Z5660 u96 96),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3046,(R Z6712 u64 64),Z3046,Z3046⟩⟩,⟨⟨Z894,(R Z4377 u96 96),Z894,Z894⟩,⟨Z1761,(R (R Z5368 u96 96) u112 112),Z1761,Z1761⟩,⟨(R u49 Z2591 49),(R Z5774 u112 112),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3244,(R (R Z7151 u64 64) u104 104),Z3244,Z3244⟩⟩,⟨⟨Z1039,(R Z4552 u96 96),Z1039,Z1039⟩,⟨Z1936,(R Z5463 u96 96),Z1936,Z1936⟩,⟨Z2762,Z6024,Z2762,Z2762⟩,⟨Z3547,Z7559,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3829,Z7825,(R u65 Z127 65)⟩,⟨Z1346,(R Z5212 u79 79),Z1346,Z1346⟩,⟨Z2240,Z5586,Z2240,Z2240⟩,⟨(R Z2972 u42 42),(R Z6520 u28 28),(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨(R Z455 u77 77),(R Z4242 u79 79),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5303 u79 79) u112 112),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u49 Z2505 49),(R Z5693 u112 112),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3082,(R Z6830 u28 28),Z3082,Z3082⟩⟩,⟨⟨Z931,Z4418,Z931,Z931⟩,⟨Z1815,(R Z5403 u112 112),Z1815,Z1815⟩,⟨Z2645,Z5803,Z2645,Z2645⟩,⟨(R (R Z3316 u96 96) u112 112),(R Z7312 u104 104),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R u24 Z1111 24),Z4588,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u103 Z2016 103),Z5496,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2781,(R Z6100 u64 64),Z2781,Z2781⟩,⟨Z3618,(R Z7688 u28 28),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R (R Z7696 u28 28) u64 64),(R u1 Z4 1)⟩,⟨Z1138,(R Z4603 u112 112),Z1138,Z1138⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z5501 u112 112),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2786,Z6132,Z2786,Z2786⟩⟩,⟨⟨(R u12 Z150 12),Z3848,Z7846,(R u12 Z150 12)⟩,⟨Z1353,(R Z5219 u79 79),Z1353,Z1353⟩,⟨(R u12 Z2249 12),Z5594,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2979,(R Z6540 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u106 Z495 106),(R Z4248 u79 79),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1505 29),(R Z5308 u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2510 113),(R Z5698 u112 112),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3087,Z6839,Z3087,Z3087⟩⟩,⟨⟨Z941,Z4445,Z941,Z941⟩,⟨Z1822,(R Z5408 u112 112),Z1822,Z1822⟩,⟨Z2651,(R Z5808 u112 112),Z2651,Z2651⟩,⟨Z3325,(R Z7346 u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3690,(R (R Z7726 u28 28) u64 64),(R u65 Z29 65)⟩,⟨Z1167,Z4677,Z1167,Z1167⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5520,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2828,Z6212,Z2828,Z2828⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3875,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1391,(R Z5237 u79 79),Z1391,Z1391⟩,⟨(R u45 Z2303 45),Z5616,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3003,(R Z6604 u104 104),Z3003,Z3003⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4298,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1566 29),Z5328,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2527 49),(R Z5719 u96 96),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6862 u64 64) u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z985,(R Z4496 u112 112),Z985,Z985⟩,⟨Z1838,Z5428,Z1838,Z1838⟩,⟨Z2672,Z5861,Z2672,Z2672⟩,⟨Z3375,(R Z7382 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3741,Z7748,(R u65 Z62 65)⟩,⟨(R u24 Z1212 24),(R Z4704 u112 112),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z5541 u96 96),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u24 Z2856 24),Z6364,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4195 u79 79),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1443,(R Z5257 u79 79),Z1443,Z1443⟩,⟨(R u45 Z2383 45),Z5647,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3032,Z6668,Z3032,Z3032⟩⟩,⟨⟨(R Z747 u16 16),Z4347,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5353,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2574,(R Z5748 u96 96),Z2574,Z2574⟩,⟨Z3206,Z7029,Z3206,Z3206⟩⟩,⟨⟨Z1019,(R (R Z4536 u96 96) u112 112),Z1019,Z1019⟩,⟨(R Z1870 u104 104),(R Z5449 u112 112),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2734,Z5976,Z2734,Z2734⟩,⟨Z3491,(R Z7539 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3799,(R Z7801 u104 104),(R u1 Z100 1)⟩,⟨Z1304,(R (R Z5197 u79 79) u96 96),Z1304,Z1304⟩,⟨Z2222,Z5575,Z2222,Z2222⟩,⟨(R u113 Z2933 113),Z6432,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4218 u79 79),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1483 29),(R Z5279 u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2490 49),(R Z5667 u112 112),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3051,(R Z6778 u64 64),Z3051,Z3051⟩⟩,⟨⟨Z908,Z4384,Z908,Z908⟩,⟨Z1789,(R Z5377 u112 112),Z1789,Z1789⟩,⟨(R u113 Z2612 113),(R Z5779 u112 112),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3261,(R Z7239 u28 28),Z3261,Z3261⟩⟩,⟨⟨(R u29 Z1050 29),Z4567,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1948,Z5470,Z1948,Z1948⟩,⟨Z2770,Z6052,Z2770,Z2770⟩,⟨Z3574,(R (R Z7587 u28 28) u64 64),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3642,(R (R Z7704 u28 28) u64 64),(R u1 Z10 1)⟩,⟨(R Z1143 u88 88),Z4608,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R u103 Z2028 103) u104 104),Z5505,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2809,Z6148,Z2809,Z2809⟩⟩,⟨⟨(R u72 Z174 72),Z3854,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1357,(R Z5223 u79 79),Z1357,Z1357⟩,⟨(R u12 Z2261 12),(R Z5598 u96 96),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z2985,Z6556,Z2985,Z2985⟩⟩,⟨⟨Z512,Z4254,Z512,Z512⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5312 u79 79),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2514 113),Z5702,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3091,Z6845,Z3091,Z3091⟩⟩,⟨⟨Z960,(R Z4451 u112 112),Z960,Z960⟩,⟨Z1826,Z5413,Z1826,Z1826⟩,⟨Z2659,Z5812,Z2659,Z2659⟩,⟨Z3331,(R Z7354 u104 104),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3704,(R Z7733 u104 104),(R u65 Z34 65)⟩,⟨(R Z1195 u88 88),Z4684,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2122 109),(R Z5527 u112 112),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2832 103),(R Z6232 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),Z3879,(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨Z1400,(R Z5243 u79 79),Z1400,Z1400⟩,⟨(R u45 Z2312 45),Z5622,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3009,(R Z6620 u104 104),Z3009,Z3009⟩⟩,⟨⟨(R u12 Z580 12),Z4310,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1590 93),Z5334,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2531 49),(R Z5723 u96 96),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6877 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u24 Z990 24),Z4510,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1848,(R Z5432 u96 96),Z1848,Z1848⟩,⟨Z2676,(R Z5865 u112 112),Z2676,Z2676⟩,⟨Z3390,(R Z7394 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,(R Z7770 u104 104),(R u65 Z66 65)⟩,⟨(R u24 (R Z1224 u8 8) 24),Z4714,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨Z2189,Z5548,Z2189,Z2189⟩,⟨Z2868,Z6380,Z2868,Z2868⟩⟩,⟨⟨Z314,(R Z4201 u79 79),Z314,Z314⟩,⟨(R (R Z1462 u76 76) u96 96),(R (R (R Z5263 u79 79) u96 96) u112 112),(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R u45 Z2395 45),Z5651,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3037,Z6684,Z3037,Z3037⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4354,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1735,Z5359,Z1735,Z1735⟩,⟨(R u49 Z2578 49),(R Z5752 u96 96),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3211,(R Z7106 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z1029,(R Z4543 u96 96),Z1029,Z1029⟩,⟨(R u109 Z1905 109),(R Z5454 u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2748,Z5996,Z2748,Z2748⟩,⟨Z3498,(R Z7543 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3816,(R (R Z7807 u64 64) u104 104),(R u1 Z104 1)⟩,⟨(R Z1329 u28 28),(R Z5205 u79 79),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2230,(R Z5579 u112 112),Z2230,Z2230⟩,⟨Z2947,(R Z6448 u64 64),Z2947,Z2947⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z4232 u79 79),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1488 93),(R Z5283 u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2494 49),Z5671,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3060,(R Z6805 u64 64),Z3060,Z3060⟩⟩,⟨⟨Z923,Z4388,Z923,Z923⟩,⟨(R u103 Z1798 103),Z5381,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2616 113),Z5783,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3295,(R Z7249 u104 104),Z3295,Z3295⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4572 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1969,(R Z5476 u112 112),Z1969,Z1969⟩,⟨Z2774,(R Z6072 u104 104),Z2774,Z2774⟩,⟨Z3593,(R Z7608 u104 104),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R (R Z7710 u28 28) u104 104),(R u65 Z21 65)⟩,⟨Z1148,Z4615,Z1148,Z1148⟩,⟨Z2044,(R Z5510 u96 96),Z2044,Z2044⟩,⟨Z2817,Z6164,Z2817,Z2817⟩⟩,⟨⟨Z194,Z3858,Z194,Z194⟩,⟨Z1380,(R Z5229 u79 79),Z1380,Z1380⟩,⟨(R u106 Z2271 106),(R Z5604 u96 96),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u106 Z2989 106),(R Z6572 u104 104),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u12 Z522 12),Z4274,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5316 u96 96),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2518 113),Z5707,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3095,Z6850,Z3095,Z3095⟩⟩,⟨⟨Z969,(R Z4471 u96 96),Z969,Z969⟩,⟨Z1830,Z5418,Z1830,Z1830⟩,⟨Z2663,(R Z5853 u112 112),Z2663,Z2663⟩,⟨Z3341,Z7364,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,(R Z7740 u64 64),(R u1 Z38 1)⟩,⟨(R Z1199 u88 88),Z4692,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u106 Z2170 106),Z5531,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2841,Z6260,Z2841,Z2841⟩⟩,⟨⟨Z283,Z3883,Z283,Z283⟩,⟨Z1406,(R (R Z5247 u79 79) u96 96),Z1406,Z1406⟩,⟨(R u109 Z2322 109),Z5639,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3016,Z6636,Z3016,Z3016⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4322,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5338,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2551 113),(R Z5740 u96 96),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3180 u64 64),(R Z6951 u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u24 Z996 24),(R Z4517 u96 96),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1858,(R Z5438 u112 112),Z1858,Z1858⟩,⟨Z2680,Z5869,Z2680,Z2680⟩,⟨Z3439,Z7494,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R (R Z7775 u64 64) u104 104),(R u65 Z70 65)⟩,⟨(R u29 Z1255 29),Z4723,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2209,(R Z5554 u112 112),Z2209,Z2209⟩,⟨(R Z2888 u88 88),Z6396,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R Z4207 u79 79),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u29 Z1468 29),(R (R Z5267 u79 79) u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5657 u96 96),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3043,(R Z6700 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4366,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u106 Z1752 106),(R Z5363 u96 96),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2588 49),Z5758,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R Z3235 u64 64),(R Z7145 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z1036 u88 88),(R Z4548 u96 96),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 Z1917 109),(R Z5460 u96 96),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2754,Z6012,Z2754,Z2754⟩,⟨Z3506,(R Z7551 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3823,(R Z7813 u104 104),(R u65 Z118 65)⟩,⟨Z1341,(R Z5209 u79 79),Z1341,Z1341⟩,⟨Z2237,Z5583,Z2237,Z2237⟩,⟨(R Z2967 u42 42),(R Z6508 u28 28),(R Z2967 u42 42),(R Z2967 u42 42)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4238 u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1493 93),(R Z5300 u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2499 49),Z5677,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R (R Z3078 u28 28) u64 64),Z6812,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z928,(R Z4404 u112 112),Z928,Z928⟩,⟨(R u103 Z1809 103),Z5387,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2640,Z5787,Z2640,Z2640⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7277 u64 64),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨(R u24 Z1106 24),Z4580,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R Z1975 u110 110),Z5480,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2778,Z6088,Z2778,Z2778⟩,⟨Z3614,(R Z7617 u64 64),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3672,(R (R Z7717 u28 28) u64 64),(R u65 Z25 65)⟩,⟨(R u24 Z1155 24),Z4620,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z5516 u112 112),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u103 Z2821 103),(R Z6192 u28 28),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u65 Z227 65),Z3866,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1384 u28 28),(R Z5233 u79 79),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2297 45),Z5611,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2994,Z6588,Z2994,Z2994⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4292,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1556 29),(R Z5322 u112 112),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2523 49),(R Z5713 u96 96),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3099,(R Z6857 u104 104),Z3099,Z3099⟩⟩,⟨⟨Z980,Z4491,Z980,Z980⟩,⟨Z1834,Z5422,Z1834,Z1834⟩,⟨Z2668,Z5857,Z2668,Z2668⟩,⟨Z3357,(R Z7373 u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,(R Z7744 u104 104),(R u1 Z42 1)⟩,⟨(R u24 Z1205 24),(R Z4699 u112 112),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u106 Z2177 106),(R (R Z5537 u96 96) u112 112),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u24 Z2847 24),Z6288,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),(R Z3931 u96 96),(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨Z1410,(R (R Z5253 u79 79) u112 112),Z1410,Z1410⟩,⟨(R u45 Z2331 45),(R Z5643 u112 112),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3028,(R Z6652 u64 64),Z3028,Z3028⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4334,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5348,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2555 113),(R (R Z5744 u96 96) u112 112),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3195,(R Z6987 u28 28),Z3195,Z3195⟩⟩,⟨⟨Z1005,(R Z4530 u96 96),Z1005,Z1005⟩,⟨(R Z1865 u104 104),Z5442,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2714 113),(R Z5950 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3465,(R Z7517 u28 28),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3774,Z7789,(R u1 Z90 1)⟩,⟨(R u93 Z1287 93),Z4732,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2214,Z5558,Z2214,Z2214⟩,⟨(R (R Z2892 u88 88) u104 104),Z6416,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R (R Z4212 u79 79) u96 96),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u29 Z1473 29),(R Z5273 u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5661 u96 96),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3047,(R Z6753 u28 28),Z3047,Z3047⟩⟩,⟨⟨Z897,(R Z4378 u96 96),Z897,Z897⟩,⟨Z1765,(R Z5371 u96 96),Z1765,Z1765⟩,⟨(R u113 Z2602 113),Z5775,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3245,(R Z7157 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R Z1040 u88 88),Z4553,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1937,Z5464,Z1937,Z1937⟩,⟨Z2763,(R Z6028 u64 64),Z2763,Z2763⟩,⟨Z3564,(R Z7579 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,Z7833,(R u65 Z128 65)⟩,⟨Z1347,(R Z5213 u79 79),Z1347,Z1347⟩,⟨Z2241,(R Z5587 u96 96),Z2241,Z2241⟩,⟨Z2973,(R Z6524 u28 28),Z2973,Z2973⟩⟩,⟨⟨Z459,(R Z4243 u79 79),Z459,Z459⟩,⟨Z1500,(R (R Z5304 u79 79) u112 112),Z1500,Z1500⟩,⟨(R u113 Z2506 113),Z5694,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3083,(R (R Z6831 u28 28) u104 104),Z3083,Z3083⟩⟩,⟨⟨Z932,Z4420,Z932,Z932⟩,⟨Z1818,Z5404,Z1818,Z1818⟩,⟨Z2646,Z5804,Z2646,Z2646⟩,⟨Z3317,Z7313,Z3317,Z3317⟩⟩,⟨⟨Z1114,Z4597,Z1114,Z1114⟩,⟨(R u103 Z2019 103),Z5497,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2782,Z6108,Z2782,Z2782⟩,⟨Z3619,(R (R Z7689 u28 28) u104 104),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3637,(R (R Z7697 u28 28) u104 104),(R u1 Z6 1)⟩,⟨Z1139,(R Z4604 u112 112),Z1139,Z1139⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z5502 u112 112),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2787,Z6136,Z2787,Z2787⟩⟩,⟨⟨(R u12 Z161 12),Z3850,(R Z7848 u64 64),(R u12 Z161 12)⟩,⟨Z1354,(R Z5220 u79 79),Z1354,Z1354⟩,⟨(R u12 Z2251 12),Z5595,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u106 Z2982 106),Z6544,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u78 Z502 78),(R Z4250 u79 79),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u29 Z1507 29),(R Z5309 u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2511 113),(R Z5699 u112 112),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3088,(R Z6840 u104 104),Z3088,Z3088⟩⟩,⟨⟨Z957,Z4446,Z957,Z957⟩,⟨Z1823,(R Z5410 u112 112),Z1823,Z1823⟩,⟨Z2652,(R Z5809 u112 112),Z2652,Z2652⟩,⟨Z3326,(R Z7347 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3691,(R (R Z7729 u28 28) u64 64),(R u65 Z30 65)⟩,⟨Z1187,Z4679,Z1187,Z1187⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z5521 u96 96),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u103 Z2829 103),Z6216,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3876,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1394,(R Z5238 u79 79),Z1394,Z1394⟩,⟨(R u45 Z2304 45),Z5619,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3004,(R Z6608 u104 104),Z3004,Z3004⟩⟩,⟨⟨(R u12 Z567 12),Z4300,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1567 29),(R Z5329 u96 96),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2528 49),(R (R Z5720 u96 96) u112 112),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6863,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z986,Z4502,Z986,Z986⟩,⟨Z1843,Z5429,Z1843,Z1843⟩,⟨Z2673,Z5862,Z2673,Z2673⟩,⟨Z3382,(R Z7387 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R Z7753 u64 64),(R u65 Z63 65)⟩,⟨(R u24 Z1214 24),(R Z4706 u112 112),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R (R u106 Z2185 106) u110 110),Z5542,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u24 Z2859 24),Z6368,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z292,(R Z4198 u79 79),Z292,Z292⟩,⟨Z1448,(R (R Z5258 u79 79) u96 96),Z1448,Z1448⟩,⟨(R u45 Z2385 45),Z5648,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3033,(R Z6672 u64 64),Z3033,Z3033⟩⟩,⟨⟨(R Z748 u16 16),(R Z4350 u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1712,Z5354,Z1712,Z1712⟩,⟨Z2575,(R Z5749 u96 96),Z2575,Z2575⟩,⟨(R Z3207 u110 110),(R Z7042 u28 28),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z1023,(R Z4538 u96 96),Z1023,Z1023⟩,⟨Z1871,Z5450,Z1871,Z1871⟩,⟨Z2736,Z5980,Z2736,Z2736⟩,⟨Z3493,(R Z7540 u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3800,(R (R Z7802 u64 64) u104 104),(R u1 Z101 1)⟩,⟨Z1307,(R Z5199 u79 79),Z1307,Z1307⟩,⟨Z2223,Z5576,Z2223,Z2223⟩,⟨(R u113 Z2934 113),Z6436,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4219 u79 79),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1484 93),(R (R Z5280 u79 79) u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2491 49),Z5668,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3052,(R Z6795 u28 28),Z3052,Z3052⟩⟩,⟨⟨Z920,Z4385,Z920,Z920⟩,⟨(R Z1791 u39 39),Z5378,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2613 113),(R Z5780 u112 112),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3263,(R (R Z7240 u28 28) u104 104),Z3263,Z3263⟩⟩,⟨⟨(R u93 Z1070 93),Z4568,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1949,Z5471,Z1949,Z1949⟩,⟨Z2771,(R Z6060 u28 28),Z2771,Z2771⟩,⟨Z3575,(R Z7589 u104 104),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3644,(R (R Z7705 u28 28) u104 104),(R u1 Z13 1)⟩,⟨(R Z1144 u88 88),Z4610,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2029 103),Z5507,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2810 u39 39),Z6152,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u72 Z179 72),Z3855,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1358,(R (R Z5224 u79 79) u96 96),Z1358,Z1358⟩,⟨(R u12 Z2262 12),(R Z5599 u96 96),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u106 Z2986 106),Z6560,(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R u12 Z513 12),Z4258,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1533 93),Z5313,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2515 113),Z5703,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3092,(R Z6847 u64 64),Z3092,Z3092⟩⟩,⟨⟨Z962,(R Z4452 u112 112),Z962,Z962⟩,⟨Z1827,Z5414,Z1827,Z1827⟩,⟨Z2660,Z5814,Z2660,Z2660⟩,⟨Z3333,Z7356,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z35,Z3706,Z7734,Z35⟩,⟨(R Z1196 u88 88),Z4686,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2128 109),Z5528,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2833 103),Z6244,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u72 Z276 72),Z3880,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1401,(R Z5244 u79 79),Z1401,Z1401⟩,⟨(R u109 Z2318 109),Z5623,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3011,(R Z6624 u104 104),Z3011,Z3011⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4312,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1592 93),(R Z5335 u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2532 49),(R Z5724 u96 96),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3158,(R Z6921 u28 28),Z3158,Z3158⟩⟩,⟨⟨Z992,(R Z4514 u96 96),Z992,Z992⟩,⟨Z1852,Z5433,Z1852,Z1852⟩,⟨Z2677,(R Z5866 u112 112),Z2677,Z2677⟩,⟨Z3432,(R Z7397 u64 64),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3761,(R Z7771 u104 104),(R u65 Z67 65)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z4719,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨Z2197,Z5549,Z2197,Z2197⟩,⟨Z2871,Z6384,Z2871,Z2871⟩⟩,⟨⟨Z317,(R Z4202 u79 79),Z317,Z317⟩,⟨(R Z1463 u76 76),(R (R Z5264 u79 79) u96 96),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u45 Z2398 45),Z5652,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3038,(R Z6688 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4356,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1736 u42 42),Z5360,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2579 49),Z5755,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R Z3232 u64 64),(R Z7119 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1030,(R Z4544 u96 96),Z1030,Z1030⟩,⟨(R u109 Z1906 109),(R Z5455 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2749,(R Z6000 u104 104),Z2749,Z2749⟩,⟨Z3500,(R Z7544 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3818,(R Z7808 u104 104),(R u65 Z115 65)⟩,⟨(R Z1330 u28 28),(R Z5206 u79 79),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2233,(R Z5580 u112 112),Z2233,Z2233⟩,⟨Z2953,(R Z6496 u28 28),Z2953,Z2953⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4234 u79 79) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1489 93),(R Z5284 u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2495 49),Z5674,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3066,(R Z6807 u28 28),Z3066,Z3066⟩⟩,⟨⟨Z924,Z4399,Z924,Z924⟩,⟨Z1799,Z5384,Z1799,Z1799⟩,⟨(R u113 Z2617 113),Z5784,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3301,(R Z7257 u104 104),Z3301,Z3301⟩⟩,⟨⟨(R u93 Z1083 93),Z4576,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1971 u104 104) u110 110),Z5477,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z2775,Z6076,Z2775,Z2775⟩,⟨Z3595,(R (R Z7611 u64 64) u104 104),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R (R (R Z7711 u28 28) u64 64) u104 104),(R u65 Z22 65)⟩,⟨(R u24 Z1149 24),Z4616,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2047,Z5511,Z2047,Z2047⟩,⟨Z2818,(R Z6168 u64 64),Z2818,Z2818⟩⟩,⟨⟨(R u1 Z195 1),Z3860,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1381 u28 28),(R (R Z5230 u79 79) u112 112),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2276,(R Z5605 u96 96),Z2276,Z2276⟩,⟨Z2990,Z6576,Z2990,Z2990⟩⟩,⟨⟨Z531,Z4276,Z531,Z531⟩,⟨Z1553,Z5317,Z1553,Z1553⟩,⟨(R u113 Z2519 113),(R Z5708 u96 96),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3096,Z6853,Z3096,Z3096⟩⟩,⟨⟨Z970,Z4474,Z970,Z970⟩,⟨Z1831,Z5419,Z1831,Z1831⟩,⟨Z2665,(R Z5854 u112 112),Z2665,Z2665⟩,⟨Z3351,(R Z7369 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,(R Z7741 u104 104),(R u1 Z39 1)⟩,⟨Z1200,(R Z4695 u112 112),Z1200,Z1200⟩,⟨(R u106 Z2171 106),(R Z5532 u96 96),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2843,(R Z6264 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),Z3884,(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨Z1407,(R Z5248 u79 79),Z1407,Z1407⟩,⟨(R u109 Z2323 109),Z5640,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3018,Z6640,Z3018,Z3018⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4326 u96 96),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5339,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2552 113),(R Z5741 u96 96),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3181 u64 64),Z6956,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z999,(R Z4518 u96 96),Z999,Z999⟩,⟨Z1859,Z5439,Z1859,Z1859⟩,⟨(R u49 Z2682 49),Z5870,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3460,(R Z7500 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3765,Z7776,(R u65 Z71 65)⟩,⟨(R u29 Z1261 29),Z4727,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2210,Z5555,Z2210,Z2210⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6400 u64 64),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u72 Z329 72),(R Z4208 u79 79),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1469 29),(R Z5268 u79 79),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2440,(R (R Z5658 u96 96) u112 112),Z2440,Z2440⟩,⟨Z3044,Z6704,Z3044,Z3044⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4368,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u106 Z1755 106),(R Z5364 u96 96),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2589 49),Z5759,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3237,(R Z7147 u104 104),Z3237,Z3237⟩⟩,⟨⟨(R Z1037 u88 88),(R Z4550 u96 96),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1924,(R Z5461 u96 96),Z1924,Z1924⟩,⟨Z2757,Z6016,Z2757,Z2757⟩,⟨Z3545,Z7552,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3824,(R (R Z7814 u64 64) u104 104),(R u65 Z125 65)⟩,⟨Z1344,(R Z5210 u79 79),Z1344,Z1344⟩,⟨Z2238,Z5584,Z2238,Z2238⟩,⟨(R Z2969 u42 42),(R Z6512 u28 28),(R Z2969 u42 42),(R Z2969 u42 42)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4239 u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1495 93),(R Z5301 u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2501 49),Z5678,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3079,(R Z6817 u64 64),Z3079,Z3079⟩⟩,⟨⟨Z929,Z4406,Z929,Z929⟩,⟨(R u103 Z1810 103),Z5388,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2642,Z5788,Z2642,Z2642⟩,⟨(R (R Z3314 u96 96) u112 112),Z7285,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R u24 Z1107 24),Z4583,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z5494 u112 112),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z2779,Z6092,Z2779,Z2779⟩,⟨Z3615,(R Z7622 u64 64),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3675,(R Z7718 u28 28),(R u65 Z26 65)⟩,⟨(R u24 Z1158 24),(R Z4674 u112 112),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z2056 u8 8),Z5517,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2822,Z6196,Z2822,Z2822⟩⟩,⟨⟨(R u65 Z232 65),Z3868,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1385 u28 28),(R Z5234 u79 79),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2298 45),Z5613,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2999,Z6592,Z2999,Z2999⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z4294 u112 112),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1557 29),Z5323,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2524 49),(R Z5714 u96 96),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3100,(R Z6858 u104 104),Z3100,Z3100⟩⟩,⟨⟨Z981,Z4492,Z981,Z981⟩,⟨Z1835,Z5425,Z1835,Z1835⟩,⟨Z2669,Z5858,Z2669,Z2669⟩,⟨Z3359,(R (R Z7376 u64 64) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,(R Z7745 u104 104),(R u1 Z43 1)⟩,⟨(R u24 Z1206 24),(R Z4700 u112 112),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u106 Z2178 106),(R Z5538 u96 96),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u24 Z2850 24),(R Z6292 u64 64),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),(R Z4190 u79 79),(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨Z1411,(R Z5254 u79 79),Z1411,Z1411⟩,⟨(R u45 Z2332 45),(R Z5644 u112 112),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3029,Z6656,Z3029,Z3029⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),Z4335,(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5350,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2556 113),(R (R Z5745 u96 96) u112 112),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3199,(R (R Z6991 u28 28) u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u24 Z1008 24),(R Z4531 u96 96),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1866 u104 104),(R Z5443 u96 96),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2719 113),Z5956,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3467,(R (R Z7521 u28 28) u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3793,(R Z7797 u104 104),(R u1 Z91 1)⟩,⟨(R u93 Z1292 93),(R Z5193 u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2217,(R Z5572 u112 112),Z2217,Z2217⟩,⟨(R u49 Z2895 49),(R Z6420 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R Z4214 u79 79),(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u29 Z1475 29),(R Z5274 u79 79),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5662 u96 96),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3048,(R Z6756 u104 104),Z3048,Z3048⟩⟩,⟨⟨Z901,(R Z4379 u96 96),Z901,Z901⟩,⟨(R Z1786 u39 39),(R Z5372 u96 96),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2603 113),Z5776,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3258,Z7165,Z3258,Z3258⟩⟩,⟨⟨(R Z1041 u88 88),Z4554,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1940,Z5467,Z1940,Z1940⟩,⟨Z2764,Z6032,Z2764,Z2764⟩,⟨Z3566,(R (R Z7580 u28 28) u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3842,Z7835,(R u65 Z129 65)⟩,⟨Z1348,(R Z5216 u79 79),Z1348,Z1348⟩,⟨Z2242,Z5589,Z2242,Z2242⟩,⟨(R u106 Z2975 106),(R Z6528 u28 28),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R u12 Z462 12),(R Z4244 u79 79),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u29 Z1501 29),(R (R Z5305 u79 79) u112 112),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2507 113),Z5695,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3084,(R Z6832 u28 28),Z3084,Z3084⟩⟩,⟨⟨Z933,(R Z4426 u96 96),Z933,Z933⟩,⟨Z1819,Z5405,Z1819,Z1819⟩,⟨Z2648,Z5805,Z2648,Z2648⟩,⟨Z3318,(R Z7319 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z1127,Z4599,Z1127,Z1127⟩,⟨(R u103 Z2020 103),Z5498,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2783,Z6116,Z2783,Z2783⟩,⟨Z3620,(R Z7690 u28 28),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3639,(R Z7698 u28 28),(R u1 Z7 1)⟩,⟨Z1140,Z4606,Z1140,Z1140⟩,⟨(R (R u103 Z2026 103) u104 104),Z5503,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2796,(R Z6140 u104 104),Z2796,Z2796⟩⟩,⟨⟨(R Z164 u8 8),Z3852,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1355,(R Z5221 u79 79),Z1355,Z1355⟩,⟨(R u12 Z2252 12),Z5596,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2983,Z6548,Z2983,Z2983⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),(R Z4251 u79 79),(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨(R u29 Z1509 29),(R Z5310 u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2512 113),(R Z5700 u112 112),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3089,Z6841,Z3089,Z3089⟩⟩,⟨⟨Z958,Z4447,Z958,Z958⟩,⟨Z1824,(R Z5411 u112 112),Z1824,Z1824⟩,⟨Z2653,(R Z5810 u112 112),Z2653,Z2653⟩,⟨Z3327,(R Z7348 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3694,(R (R Z7731 u28 28) u64 64),(R u65 Z31 65)⟩,⟨Z1192,Z4680,Z1192,Z1192⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5522,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u103 Z2830 103),Z6220,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z270 u8 8),Z3877,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1395,(R Z5241 u79 79),Z1395,Z1395⟩,⟨(R u45 Z2305 45),(R Z5620 u112 112),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3005,(R Z6612 u104 104),Z3005,Z3005⟩⟩,⟨⟨(R u12 Z569 12),Z4304,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1568 29),Z5330,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2529 49),(R Z5721 u96 96),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6868 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z988,Z4503,Z988,Z988⟩,⟨Z1846,Z5430,Z1846,Z1846⟩,⟨Z2674,(R Z5863 u112 112),Z2674,Z2674⟩,⟨Z3384,Z7390,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,Z7761,(R u65 Z64 65)⟩,⟨(R u24 Z1216 24),(R Z4707 u112 112),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R (R u106 Z2187 106) u110 110),Z5545,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R Z2861 u64 64),(R Z6372 u104 104),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4199 u79 79),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1454,(R (R Z5259 u79 79) u96 96),Z1454,Z1454⟩,⟨(R u45 Z2386 45),Z5649,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3034,Z6676,Z3034,Z3034⟩⟩,⟨⟨Z750,(R Z4351 u112 112),Z750,Z750⟩,⟨(R Z1733 u42 42),Z5357,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2576 49),(R Z5750 u96 96),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R Z3208 u110 110),(R Z7087 u104 104),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z1024,(R Z4540 u96 96),Z1024,Z1024⟩,⟨(R u45 Z1879 45),Z5451,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2742,(R Z5988 u28 28),Z2742,Z2742⟩,⟨Z3495,(R Z7541 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3811,(R Z7803 u104 104),(R u1 Z102 1)⟩,⟨Z1327,(R (R Z5203 u79 79) u112 112),Z1327,Z1327⟩,⟨Z2224,(R Z5577 u112 112),Z2224,Z2224⟩,⟨Z2942,Z6440,Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4220 u79 79),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1485 93),(R Z5281 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2492 49),Z5669,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3054,(R Z6798 u104 104),Z3054,Z3054⟩⟩,⟨⟨Z921,Z4386,Z921,Z921⟩,⟨(R u103 Z1796 103),Z5379,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2614 113),(R Z5781 u112 112),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3291,(R Z7242 u28 28),Z3291,Z3291⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4570 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1956,Z5472,Z1956,Z1956⟩,⟨Z2772,Z6064,Z2772,Z2772⟩,⟨Z3589,(R Z7605 u104 104),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,(R (R Z7706 u28 28) u104 104),(R u1 Z18 1)⟩,⟨(R Z1145 u88 88),Z4612,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2041,Z5508,Z2041,Z2041⟩,⟨Z2815,Z6156,Z2815,Z2815⟩⟩,⟨⟨(R u72 Z186 72),Z3856,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1359,(R Z5225 u79 79),Z1359,Z1359⟩,⟨(R Z2263 u42 42),(R Z5602 u96 96),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z2987,Z6564,Z2987,Z2987⟩⟩,⟨⟨(R u12 Z518 12),(R Z4270 u96 96),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5314,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2516 113),Z5705,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3093,(R Z6848 u104 104),Z3093,Z3093⟩⟩,⟨⟨Z967,Z4459,Z967,Z967⟩,⟨Z1828,Z5416,Z1828,Z1828⟩,⟨Z2661,Z5815,Z2661,Z2661⟩,⟨Z3335,Z7358,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,Z7735,(R u1 Z36 1)⟩,⟨(R Z1197 u88 88),Z4687,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u106 Z2165 106),Z5529,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2835,(R Z6252 u28 28),Z2835,Z2835⟩⟩,⟨⟨(R u72 Z277 72),Z3881,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1402,(R Z5245 u79 79),Z1402,Z1402⟩,⟨(R u109 Z2319 109),Z5624,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3012,(R (R Z6628 u64 64) u104 104),Z3012,Z3012⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4314,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1594 93),Z5336,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2549 113),(R (R Z5738 u96 96) u112 112),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3175,Z6925,Z3175,Z3175⟩⟩,⟨⟨Z993,(R Z4515 u96 96),Z993,Z993⟩,⟨Z1853,Z5434,Z1853,Z1853⟩,⟨Z2678,(R Z5867 u112 112),Z2678,Z2678⟩,⟨Z3434,(R Z7490 u28 28),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R Z7773 u104 104),(R u65 Z68 65)⟩,⟨(R u24 (R Z1227 u8 8) 24),Z4720,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨Z2198,Z5550,Z2198,Z2198⟩,⟨Z2877,Z6388,Z2877,Z2877⟩⟩,⟨⟨(R Z321 u8 8),(R Z4203 u79 79),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R (R Z1464 u76 76) u96 96),(R (R Z5265 u79 79) u96 96),(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5653 u96 96),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3041,Z6692,Z3041,Z3041⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4358,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1737 u42 42),Z5361,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2586 49),(R Z5756 u112 112),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨(R Z3233 u64 64),(R (R Z7127 u28 28) u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z1031,(R Z4546 u96 96),Z1031,Z1031⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5458 u96 96),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2750,Z6004,Z2750,Z2750⟩,⟨Z3501,(R (R Z7545 u64 64) u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3820,(R Z7810 u104 104),(R u65 Z116 65)⟩,⟨(R Z1333 u28 28),(R Z5207 u79 79),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2235,Z5581,Z2235,Z2235⟩,⟨Z2959,(R Z6500 u28 28),Z2959,Z2959⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4235 u79 79) u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1490 93),(R (R Z5298 u79 79) u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2496 49),(R Z5675 u112 112),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z6810 u104 104),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z926,(R Z4402 u112 112),Z926,Z926⟩,⟨Z1800,(R Z5385 u112 112),Z1800,Z1800⟩,⟨Z2626,Z5785,Z2626,Z2626⟩,⟨(R Z3311 u112 112),(R Z7265 u104 104),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨Z1091,Z4578,Z1091,Z1091⟩,⟨(R (R Z1972 u104 104) u110 110),Z5478,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z2776,Z6080,Z2776,Z2776⟩,⟨Z3596,Z7612,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3660,(R Z7713 u28 28),(R u65 Z23 65)⟩,⟨(R u24 Z1151 24),Z4618,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R (R Z2053 u8 8) u39 39),Z5512,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u103 Z2819 103),Z6180,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u65 Z221 65),Z3861,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1382 u28 28),(R Z5231 u79 79),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u106 Z2282 106),(R Z5606 u96 96),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u106 Z2991 106),Z6580,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z554,Z4277,Z554,Z554⟩,⟨(R u29 Z1554 29),Z5318,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2521 113),(R Z5711 u96 96),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3097,(R Z6855 u64 64),Z3097,Z3097⟩⟩,⟨⟨Z971,Z4476,Z971,Z971⟩,⟨Z1832,(R Z5420 u96 96),Z1832,Z1832⟩,⟨Z2666,(R Z5855 u112 112),Z2666,Z2666⟩,⟨Z3352,(R Z7370 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3724,(R Z7742 u104 104),(R u1 Z40 1)⟩,⟨(R u24 Z1202 24),(R Z4696 u112 112),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u106 Z2172 106),(R Z5533 u96 96),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u24 Z2844 24),Z6272,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u72 Z285 72),Z3885,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1408,(R Z5249 u79 79),Z1408,Z1408⟩,⟨(R u109 Z2325 109),Z5641,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3023,Z6644,Z3023,Z3023⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4330,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5342,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2553 113),(R Z5742 u96 96),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3182 u64 64),(R Z6982 u28 28),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u24 Z1001 24),(R Z4519 u96 96),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1860,Z5440,Z1860,Z1860⟩,⟨(R u113 Z2708 113),Z5871,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3462,(R (R Z7514 u28 28) u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z88,Z3767,Z7777,Z88⟩,⟨(R u93 Z1281 93),Z4728,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2211,Z5556,Z2211,Z2211⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6408 u28 28),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R (R Z4210 u79 79) u96 96),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u29 Z1471 29),(R Z5271 u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2456 u64 64),(R Z5659 u96 96),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3045,(R Z6708 u64 64),Z3045,Z3045⟩⟩,⟨⟨Z883,Z4369,Z883,Z883⟩,⟨(R u106 Z1756 106),(R Z5367 u96 96),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2590 49),Z5760,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3242,(R Z7148 u104 104),Z3242,Z3242⟩⟩,⟨⟨(R Z1038 u88 88),(R Z4551 u96 96),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1927,(R Z5462 u96 96),Z1927,Z1927⟩,⟨Z2759,Z6020,Z2759,Z2759⟩,⟨Z3546,(R Z7556 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3825,(R (R Z7817 u64 64) u104 104),(R u65 Z126 65)⟩,⟨Z1345,(R (R Z5211 u79 79) u96 96),Z1345,Z1345⟩,⟨Z2239,Z5585,Z2239,Z2239⟩,⟨(R Z2970 u42 42),(R Z6516 u28 28),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4240 u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1497 93),(R Z5302 u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2503 49),Z5679,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3080,(R Z6829 u28 28),Z3080,Z3080⟩⟩,⟨⟨Z930,Z4410,Z930,Z930⟩,⟨Z1811,Z5389,Z1811,Z1811⟩,⟨Z2644,(R Z5802 u112 112),Z2644,Z2644⟩,⟨(R (R Z3315 u96 96) u112 112),(R Z7309 u28 28),(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨(R u24 Z1108 24),Z4586,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u103 Z2015 103),Z5495,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2780,Z6096,Z2780,Z2780⟩,⟨Z3616,Z7625,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3677,(R (R Z7722 u28 28) u64 64),(R u65 Z27 65)⟩,⟨Z1160,(R Z4675 u112 112),Z1160,Z1160⟩,⟨Z2083,Z5518,Z2083,Z2083⟩,⟨(R u103 Z2823 103),Z6200,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z244 u77 77),Z3873,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1386,(R Z5235 u79 79),Z1386,Z1386⟩,⟨(R u45 Z2300 45),Z5614,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3000,Z6596,Z3000,Z3000⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z4296 u112 112),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1564 29),Z5326,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2525 49),(R Z5715 u96 96),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3102,(R Z6860 u104 104),Z3102,Z3102⟩⟩,⟨⟨Z983,(R Z4494 u112 112),Z983,Z983⟩,⟨Z1836,(R Z5426 u112 112),Z1836,Z1836⟩,⟨Z2670,Z5859,Z2670,Z2670⟩,⟨Z3372,Z7378,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3738,(R Z7746 u104 104),(R u1 Z44 1)⟩,⟨(R u24 Z1208 24),(R Z4702 u112 112),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u106 Z2182 106),(R Z5539 u96 96),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2852,Z6352,Z2852,Z2852⟩⟩,⟨⟨(R u72 Z289 72),(R Z4192 u79 79),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1412,(R Z5255 u79 79),Z1412,Z1412⟩,⟨(R u45 Z2337 45),(R Z5645 u112 112),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3030,Z6660,Z3030,Z3030⟩⟩,⟨⟨(R Z745 u16 16),Z4336,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5351,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2557 113),(R (R Z5746 u96 96) u112 112),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3202,(R Z7011 u104 104),Z3202,Z3202⟩⟩,⟨⟨Z1017,(R (R Z4534 u96 96) u112 112),Z1017,Z1017⟩,⟨(R Z1867 u104 104),Z5445,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2720 113),Z5960,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3488,(R Z7523 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3794,(R Z7798 u104 104),(R u1 Z92 1)⟩,⟨(R u93 Z1293 93),(R Z5194 u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2219,Z5573,Z2219,Z2219⟩,⟨(R u49 Z2907 49),Z6424,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4215 u79 79),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1476 29),(R Z5275 u79 79),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5663,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3049,(R Z6768 u28 28),Z3049,Z3049⟩⟩,⟨⟨Z906,(R Z4380 u96 96),Z906,Z906⟩,⟨(R Z1787 u39 39),Z5373,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2604 113),Z5777,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3259,(R Z7180 u104 104),Z3259,Z3259⟩⟩,⟨⟨Z1042,Z4556,Z1042,Z1042⟩,⟨Z1943,(R Z5468 u112 112),Z1943,Z1943⟩,⟨Z2768,Z6036,Z2768,Z2768⟩,⟨Z3570,(R Z7581 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3843,(R Z7836 u64 64),(R u65 Z130 65)⟩,⟨Z1349,(R (R Z5217 u79 79) u112 112),Z1349,Z1349⟩,⟨Z2247,Z5592,Z2247,Z2247⟩,⟨Z2976,(R (R Z6532 u28 28) u64 64),Z2976,Z2976⟩⟩,⟨⟨(R u78 Z491 78),(R Z4246 u79 79),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u29 Z1502 29),(R (R Z5306 u79 79) u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2508 113),Z5696,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3085,(R Z6833 u28 28),Z3085,Z3085⟩⟩,⟨⟨Z934,Z4430,Z934,Z934⟩,⟨Z1820,Z5406,Z1820,Z1820⟩,⟨Z2649,Z5806,Z2649,Z2649⟩,⟨Z3319,(R Z7343 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z1128,Z4600,Z1128,Z1128⟩,⟨(R u103 Z2022 103),(R Z5499 u112 112),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2784,Z6120,Z2784,Z2784⟩,⟨Z3632,(R Z7691 u28 28),Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43684 ok43684)
