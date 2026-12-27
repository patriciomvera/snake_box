import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s41029 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490079) (lf 1153022670682914852) (lf 57349)) (node (lf 1044936279761125512) (lf 1135014321366990912) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 97926681079912863791333380) (lf 105564793733166) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 1130512370469748792) (lf 16443547813) (lf 16443547813))) (node (node (lf 1140924423) (lf 3424599) (lf 1153030368606601272) (lf 1140924423)) (node (lf 131403384971407) (lf 17047249022) (lf 131403384971407) (lf 131403384971407)) (node (lf 15772246155) (lf 105565330604086) (lf 15772246155) (lf 15772246155)) (node (lf 139104127639725) (lf 8559928836122088685576) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 945853788350218387) (lf 95668450738192) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 134702322573461) (lf 6420241643651337650206) (lf 134702322573461) (lf 134702322573461)) (node (lf 134154513055892) (lf 9371909871923351961676) (lf 134154513055892) (lf 134154513055892)) (node (lf 16175145137) (lf 1153049057083326472) (lf 16175145137) (lf 16175145137))) (node (node (lf 1843393) (lf 1080971124496269356) (lf 1843393) (lf 1843393)) (node (lf 417835) (lf 9297942734051098345516) (lf 417835) (lf 417835)) (node (lf 6376054815) (lf 1130531059349127182) (lf 6376054815) (lf 6376054815)) (node (lf 14093884496544902529118) (lf 1153051256509267982) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1204363) (lf 3522861) (lf 1153022670817132582) (lf 1204363)) (node (lf 59926403964965) (lf 1144024269602144328) (lf 59926403964965) (lf 59926403964965)) (node (lf 98531217821732469624815622) (lf 8855446057362144362542) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257831) (lf 1130538759554515012) (lf 15638257831) (lf 15638257831))) (node (node (lf 909820592747806859) (lf 3260771) (lf 1153049061109858372) (lf 909820592747806859)) (node (lf 35737416605713) (lf 819749693805658128) (lf 35737416605713) (lf 35737416605713)) (node (lf 130305886822541) (lf 123157516910646) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007367613317292) (lf 6493929528659879837704) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5838921751) (lf 1335312) (lf 5838921751) (lf 5838921751)) (node (lf 30239992635415) (lf 9297942726354516951070) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415255) (lf 138552827412566) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980549875) (lf 6493992581253686394892) (lf 16980549875) (lf 16980549875))) (node (node (lf 15369347237) (lf 1080959579020197934) (lf 15369347237) (lf 15369347237)) (node (lf 4362592311) (lf 100067101294636) (lf 4362592311) (lf 4362592311)) (node (lf 193520556818520) (lf 1130533258775068692) (lf 193520556818520) (lf 193520556818520)) (node (lf 141304359002305) (lf 8560117993903508357140) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 9463472261) (lf 3359035) (lf 8707691961886615994416) (lf 9463472261)) (node (lf 130303739125901) (lf 1144026463994478659) (lf 130303739125901) (lf 130303739125901)) (node (lf 57730333745221) (lf 9371765743541136310324) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257865) (lf 140754334449752) (lf 15638257865) (lf 15638257865))) (node (node (lf 25839664226315) (lf 3408241) (lf 1153056757825585222) (lf 25839664226315)) (node (lf 1080969475564880044) (lf 1144009971319816208) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1071978770662473870) (lf 9371864829330008408128) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16175194287) (lf 9002758780282980319240) (lf 16175194287) (lf 16175194287))) (node (node (lf 3825393685) (lf 819741998096760862) (lf 3825393685) (lf 3825393685)) (node (lf 135802102669463) (lf 8265006123018195828766) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401673) (lf 1130493675550572552) (lf 5973401673) (lf 5973401673)) (node (lf 140204310421719) (lf 8707836057283482812428) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 11745419399) (lf 13087703092) (lf 11745419399) (lf 11745419399)) (node (lf 17114325175) (lf 8265105209906579554348) (lf 17114325175) (lf 17114325175)) (node (lf 1990885) (lf 140754333909014) (lf 1990885) (lf 1990885)) (node (lf 3293443) (lf 8560081966206000955414) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617368583) (lf 3260741) (lf 1153040263674527792) (lf 2617368583)) (node (lf 25841409253391) (lf 15033983072) (lf 25841409253391) (lf 25841409253391)) (node (lf 15638012101) (lf 9371909858729212428340) (lf 15638012101) (lf 15638012101)) (node (lf 68726792478797) (lf 140754334679156) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9346855575561) (lf 3391869) (lf 1153056760375722092) (lf 9346855575561)) (node (lf 31339638579237) (lf 963880277192015888) (lf 31339638579237) (lf 31339638579237)) (node (lf 16309215443) (lf 112163608428616) (lf 16309215443) (lf 16309215443)) (node (lf 1657386792527921200) (lf 7305793433487435923464) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 1220749) (lf 1135014319085289502) (lf 1220749) (lf 1220749)) (node (lf 4362543159) (lf 8855446048566051340318) (lf 4362543159) (lf 4362543159)) (node (lf 104576584825608356753915930) (lf 828739301008433164) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2072827) (lf 7969786151448175050766) (lf 2072827) (lf 2072827))) (node (node (lf 12416508041) (lf 1135007172595253302) (lf 12416508041) (lf 12416508041)) (node (lf 17248559295) (lf 8264952088618760306734) (lf 17248559295) (lf 17248559295)) (node (lf 7047258181) (lf 1130538757541249062) (lf 7047258181) (lf 7047258181)) (node (lf 3162383) (lf 1153049058022850582) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 155659) (lf 3260709) (lf 9002902910864219226148) (lf 155659)) (node (lf 3154485291) (lf 963880277192015939) (lf 3154485291) (lf 3154485291)) (node (lf 125907840344261) (lf 8265042160611307880494) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986815079) (lf 1130534360702631992) (lf 7986815079) (lf 7986815079))) (node (node (lf 13490004103) (lf 3391835) (lf 1153040264211398712) (lf 13490004103)) (node (lf 8781505959783715651750) (lf 783713199668314128) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12249052438445024641036) (lf 8855337975369133785142) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139104396091597) (lf 1152999579059339272) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12147925139) (lf 100066497314832) (lf 12147925139) (lf 12147925139)) (node (lf 134702322458773) (lf 7895981169550786134046) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106488855) (lf 9371954907919625748556) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986913395) (lf 9003083039456151584776) (lf 7986913395) (lf 7986913395))) (node (node (lf 1351843) (lf 1135001675037114412) (lf 1351843) (lf 1351843)) (node (lf 2056383) (lf 7379508371979579588652) (lf 2056383) (lf 2056383)) (node (lf 17114603743) (lf 1130538755930636302) (lf 17114603743) (lf 17114603743)) (node (lf 115457101795695841518534718) (lf 6789077440436839301140) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1597587) (lf 3506479) (lf 8781623047872106397734) (lf 1597587)) (node (lf 59926403915789) (lf 1008918477656555596) (lf 59926403915789) (lf 59926403915789)) (node (lf 118210990497927) (lf 131953073193006) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781959) (lf 1130522267014070342) (lf 16577781959) (lf 16577781959))) (node (node (lf 42332338626565) (lf 3211625) (lf 1153055658179723332) (lf 42332338626565)) (node (lf 11216124826914795126800) (lf 1080958476085461008) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1663119) (lf 9372026953419035902006) (lf 1663119) (lf 1663119)) (node (lf 69826572574767) (lf 1153003977105915912) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118209782145171) (lf 138546787147792) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104730989123407855654) (lf 98966650126366) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804653068487) (lf 9372026976508780085344) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104664461493) (lf 6789149493632830849036) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 99517413499013) (lf 1135002774548742190) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228309039) (lf 8265006130714777223212) (lf 4228309039) (lf 4228309039)) (node (lf 1843417) (lf 1130494776001740822) (lf 1843417) (lf 1843417)) (node (lf 141304224686273) (lf 1153040261795479572) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 10000375941) (lf 3522875) (lf 1153022671488221232) (lf 10000375941)) (node (lf 130303739076749) (lf 14362632278) (lf 130303739076749) (lf 130303739076749)) (node (lf 12101460469257547055112) (lf 9298023803242437673012) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1080992019110461640) (lf 1130538761970434152) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9961448974183116652550) (lf 3277173) (lf 1153052360986968152) (lf 9961448974183116652550)) (node (lf 7717953587) (lf 1135006070465789968) (lf 7717953587) (lf 7717953587)) (node (lf 1843401) (lf 9298122889031309770816) (lf 1843401) (lf 1843401)) (node (lf 17114718439) (lf 7305703361494888349704) (lf 17114718439) (lf 17114718439))) (node (node (lf 5973155863) (lf 918821190502998046) (lf 5973155863) (lf 5973155863)) (node (lf 105015642742935) (lf 8265042151815214858270) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384969) (lf 1130504670667014152) (lf 14564384969) (lf 14564384969)) (node (lf 140204310323383) (lf 6789068429939049660430) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 15503515783) (lf 864791194952532022) (lf 15503515783) (lf 15503515783)) (node (lf 9371810785588483047582) (lf 9371909854331165917228) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1990887) (lf 1130531060825522212) (lf 1990887) (lf 1990887)) (node (lf 3449251) (lf 7305739397988488773654) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4765048839) (lf 3211591) (lf 1153052358302613552) (lf 4765048839)) (node (lf 91277957943850287122169894) (lf 16107044931) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15638143177) (lf 9371954894725486215220) (lf 15638143177) (lf 15638143177)) (node (lf 62129722662989) (lf 6789032397843495747592) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10035244958226898321416) (lf 3539325) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 31339638464533) (lf 13690830864) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443449555) (lf 9298122893429356281928) (lf 16443449555) (lf 16443449555)) (node (lf 141303419363561) (lf 1153029265873731592) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10551960965571011592206) (lf 810742495423397932) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953526455) (lf 131951999451166) (lf 12953526455) (lf 12953526455)) (node (lf 1728715) (lf 1130533258238197772) (lf 1728715) (lf 1728715)) (node (lf 2072701) (lf 7305739393590442262542) (lf 2072701) (lf 2072701))) (node (node (lf 11879620745) (lf 900827140743299136) (lf 11879620745) (lf 11879620745)) (node (lf 1153027620231119024) (lf 7379517380278345973806) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7315693605) (lf 1130504673351368752) (lf 7315693605) (lf 7315693605)) (node (lf 3408145) (lf 1153012775078117412) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 9076861023945032040484) (lf 1138821)) (node (lf 7181033515) (lf 1008916274136809539) (lf 7181033515) (lf 7181033515)) (node (lf 13758931077) (lf 112161863598126) (lf 13758931077) (lf 13758931077)) (node (lf 7449927751) (lf 140754334187576) (lf 7449927751) (lf 7449927751))) (node (node (lf 1006739467) (lf 3440993) (lf 1153051259327840312) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 918821190502694928) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13758980293) (lf 8855355989767643299894) (lf 13758980293) (lf 13758980293)) (node (lf 139104127590573) (lf 6493920521460625080328) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1220741) (lf 112161125400592) (lf 1220741) (lf 1220741)) (node (lf 1098977826827436180) (lf 9297933719155262193694) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 103366625961301253300994070) (lf 139651667968076) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880275) (lf 6789041407241773760524) (lf 16577880275) (lf 16577880275))) (node (node (lf 1351717) (lf 810743601377476654) (lf 1351717) (lf 1351717)) (node (lf 137451705614506) (lf 98967589650476) (lf 137451705614506) (lf 137451705614506)) (node (lf 2089183) (lf 1130494775867523092) (lf 2089183) (lf 2089183)) (node (lf 140204310388959) (lf 6494001592850987663380) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1409359877) (lf 3195187) (lf 9076861025044543668262) (lf 1409359877)) (node (lf 90673421238059478307651596) (lf 1080976073842098252) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8486466154191170060422) (lf 139649654702126) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 1130537660177088582) (lf 1908841) (lf 1908841))) (node (node (lf 13758472331) (lf 3244397) (lf 8781623065464292442182) (lf 13758472331)) (node (lf 132503030849709) (lf 819750793317302288) (lf 132503030849709) (lf 132503030849709)) (node (lf 1958111) (lf 8265042170506912530496) (lf 1958111) (lf 1958111)) (node (lf 13503584177088541573166) (lf 7969732104954111623176) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 118209782145159) (lf 139651063988240) (lf 118209782145159) (lf 118209782145159)) (node (lf 101717107957927) (lf 7527091324072197799966) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191327264458147414166) (lf 138554572243056) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023543) (lf 7969786150348663422988) (lf 2023543) (lf 2023543))) (node (node (lf 30239724199943) (lf 864790095440904244) (lf 30239724199943) (lf 30239724199943)) (node (lf 8523341871) (lf 7896107278036934131756) (lf 8523341871) (lf 8523341871)) (node (lf 942181) (lf 1130511268676403222) (lf 942181) (lf 942181)) (node (lf 1157564759124213952) (lf 1153052356423565332) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 13221666949) (lf 3440961) (lf 1153029268558086192) (lf 13221666949)) (node (lf 1062944631225090188) (lf 1135024766928781398) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 110514274869385) (lf 7896125296833490157620) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726091) (lf 1108015258624950299) (lf 15906726091) (lf 15906726091))) (node (node (lf 96217938911371) (lf 3228023) (lf 9003074085033454960744) (lf 96217938911371)) (node (lf 12282405043) (lf 1135007169977434128) (lf 12282405043) (lf 12282405043)) (node (lf 16175079629) (lf 9298167925027583557696) (lf 16175079629) (lf 16175079629)) (node (lf 9372026984762366017710) (lf 9076590792574226530312) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5973155849) (lf 1008893184392585246) (lf 5973155849) (lf 5973155849)) (node (lf 9076653869361651925158) (lf 8855355976573503766558) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761939) (lf 1130531058946473992) (lf 761939) (lf 761939)) (node (lf 1144050111280365750) (lf 7969669057857863204878) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 8486322024707295297670) (lf 963870386754863158) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11806208975238779568176) (lf 9371954890327439704108) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925315) (lf 1130504672680280102) (lf 1925315) (lf 1925315)) (node (lf 3383707) (lf 8781478923887937257494) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355786375) (lf 3342663) (lf 7969876246530466807864) (lf 13355786375)) (node (lf 97318524510375) (lf 1135039060579942512) (lf 97318524510375) (lf 97318524510375)) (node (lf 8560262138234951729288) (lf 138550545711156) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68726792429645) (lf 5460875831733246869512) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1225005488064790536) (lf 3441023) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 93089501971846011145191444) (lf 15033171984) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16443400341) (lf 131954818023496) (lf 16443400341) (lf 16443400341)) (node (lf 141303419347177) (lf 8781541966586139164680) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12819095703) (lf 864785690951942188) (lf 12819095703) (lf 12819095703)) (node (lf 499763) (lf 139648580960286) (lf 499763) (lf 499763)) (node (lf 6510321741) (lf 1130484879860072462) (lf 6510321741) (lf 6510321741)) (node (lf 14020088513050138345532) (lf 1153022669206519822) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 15637717129) (lf 1008911880586788928) (lf 15637717129) (lf 15637717129)) (node (lf 680003) (lf 100067235512366) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 1130531061630828592) (lf 15906709733) (lf 15906709733)) (node (lf 3391763) (lf 7969786163542802956324) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 7231916401692590342182) (lf 1138823)) (node (lf 11745452171) (lf 13423108168) (lf 11745452171) (lf 11745452171)) (node (lf 56630687899719) (lf 8855401021365870575662) (lf 56630687899719) (lf 56630687899719)) (node (lf 6912794663) (lf 1130531062973005892) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624254603) (lf 3539297) (lf 8560181070686570725444) (lf 13624254603)) (node (lf 62125695688749) (lf 1134993975837704208) (lf 62125695688749) (lf 62125695688749)) (node (lf 130305886871693) (lf 8855401025763917086774) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007368016167084) (lf 8707529810309797806088) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 2080563219) (lf 117653516083216) (lf 2080563219) (lf 2080563219)) (node (lf 31339772796951) (lf 7895990176750040891422) (lf 31339772796951) (lf 31339772796951)) (node (lf 122610110881991) (lf 9371954913417183887446) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007157) (lf 8707529812508821061644) (lf 2007157) (lf 2007157))) (node (node (lf 10773348923200854310916) (lf 918829992434565166) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4094074925) (lf 7379517379178834346028) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457348696) (lf 1130511268542185492) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9445881521099197104318) (lf 7969786154746709934100) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4630618117) (lf 3359031) (lf 7231952435987167510576) (lf 4630618117)) (node (lf 97318390292621) (lf 1135019267223158860) (lf 97318390292621) (lf 97318390292621)) (node (lf 40136939708425) (lf 8264961099116549947444) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621353597059760200) (lf 1130533263338471512) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 112711552835717) (lf 3244399) (lf 9076861042636729712710) (lf 112711552835717)) (node (lf 12953460909) (lf 1008901980485435408) (lf 12953460909) (lf 12953460909)) (node (lf 13624729743) (lf 8265060184905422045248) (lf 13624729743) (lf 13624729743)) (node (lf 16175194343) (lf 1153011673687425032) (lf 16175194343) (lf 16175194343))) (node (node (lf 963870385950048390) (lf 783715955963707422) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015777091735) (lf 100066161770526) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798001593970114710) (lf 1130480481410842632) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975162423) (lf 8707691942095406694412) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 10847144907794593103878) (lf 963869282075697204) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12953575583) (lf 7896125292435443646508) (lf 12953575583) (lf 12953575583)) (node (lf 942147) (lf 1130533258909286422) (lf 942147) (lf 942147)) (node (lf 3162371) (lf 6789194535126662774806) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1543577607) (lf 3547567) (lf 9076689893756261417008) (lf 1543577607)) (node (lf 26941189349391) (lf 1080987068958376032) (lf 26941189349391) (lf 26941189349391)) (node (lf 128107668906183) (lf 8265105214304626065460) (lf 128107668906183) (lf 128107668906183)) (node (lf 9224444023324234301610) (lf 1130537662861443182) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671480967) (lf 3449251) (lf 9076870070726705397868) (lf 10671480967)) (node (lf 16308953267) (lf 1080969471201902608) (lf 16308953267) (lf 16308953267)) (node (lf 5839151123) (lf 138551351017536) (lf 5839151123) (lf 5839151123)) (node (lf 62129856913457) (lf 7969822176946659196936) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1261056277933637640) (lf 10603749406) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 9076653868811560468630) (lf 8855401012569777553438) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778315) (lf 1130538755527983112) (lf 778315) (lf 778315)) (node (lf 9372058511608756486326) (lf 7969741115451901263886) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 15637733541) (lf 1080963973643788342) (lf 15637733541) (lf 15637733541)) (node (lf 1441187619047669808) (lf 138550008840236) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8929278100447367282850) (lf 1130531060959739942) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293449) (lf 7969885235038023893014) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355901063) (lf 3457357) (lf 7969885253729721565240) (lf 13355901063)) (node (lf 97318524477583) (lf 16912449603) (lf 97318524477583) (lf 97318524477583)) (node (lf 15772262603) (lf 7527136373262611120182) (lf 15772262603) (lf 15772262603)) (node (lf 110016382146554406048989228) (lf 6789041405042750504968) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10134659219) (lf 86865915133968) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740181) (lf 1144046255204073488) (lf 101716973740181) (lf 101716973740181)) (node (lf 16443285653) (lf 8265105227498765598796) (lf 16443285653) (lf 16443285653)) (node (lf 141303419347121) (lf 8560262102494514708488) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 999903581552427150) (lf 1008900885470511148) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 516147) (lf 7895990184446622285868) (lf 516147) (lf 516147)) (node (lf 6510338135) (lf 1130504671069667342) (lf 6510338135) (lf 6510338135)) (node (lf 140754468946164) (lf 8781623034677966864398) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 15637880969) (lf 12886237248) (lf 15637880969) (lf 15637880969)) (node (lf 1728707) (lf 7527136368864564609070) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 1130538758212337712) (lf 16443613413) (lf 16443613413)) (node (lf 3359007) (lf 9002803831672416895012) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 90117) (lf 3178789) (lf 1153029267752779812) (lf 90117)) (node (lf 1044936280432230536) (lf 1144019869408149568) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 11953940559313576148996) (lf 9298023799943902789678) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15369543845) (lf 1130522266074546232) (lf 15369543845) (lf 15369543845))) (node (node (lf 1140924421) (lf 3490135) (lf 8560262128882793775160) (lf 1140924421)) (node (lf 105015105872015) (lf 1144052854756982908) (lf 105015105872015) (lf 105015105872015)) (node (lf 1679437) (lf 9298023804341949300790) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 8707502788712033533960) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1220629) (lf 107214061027344) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 6715389548831227346974) (lf 101716973625493) (lf 101716973625493)) (node (lf 134154915709076) (lf 8855446073854818779212) (lf 134154915709076) (lf 134154915709076)) (node (lf 17248952497) (lf 9003074032256896827400) (lf 17248952497) (lf 17248952497))) (node (node (lf 15033958558) (lf 11544059948) (lf 15033958558) (lf 15033958558)) (node (lf 94905178124558540946620442) (lf 9371729710346070769708) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523603999) (lf 1130533258372415502) (lf 8523603999) (lf 8523603999)) (node (lf 14093884496544902529086) (lf 1153052356020912142) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1335435) (lf 3359023) (lf 1153029267886997542) (lf 1335435)) (node (lf 26941055082509) (lf 963882476215304227) (lf 26941055082509) (lf 26941055082509)) (node (lf 12027736550504384708614) (lf 123156980039726) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577847527) (lf 140750642249755) (lf 16577847527) (lf 16577847527))) (node (node (lf 1155085) (lf 3309923) (lf 9076861041537218084932) (lf 1155085)) (node (lf 62126769446957) (lf 864785690750451728) (lf 62126769446957) (lf 62126769446957)) (node (lf 1062962225558880396) (lf 9298167919530025418806) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1957999) (lf 6789077433839769534472) (lf 1957999) (lf 1957999))) (node (node (lf 47832447049751) (lf 548880) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424633258023) (lf 9371729702649489375262) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116164807) (lf 139652339056726) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664576181) (lf 6789140486433576091660) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12148056197) (lf 11678277678) (lf 12148056197) (lf 12148056197)) (node (lf 4362592303) (lf 9371765739143089799212) (lf 4362592303) (lf 4362592303)) (node (lf 193520556802136) (lf 1130534358286712852) (lf 193520556802136) (lf 193520556802136)) (node (lf 141304358904033) (lf 8707691946493453205524) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 10000343173) (lf 3391803) (lf 8781478938181588418608) (lf 10000343173)) (node (lf 97318390243469) (lf 1144026468625399884) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933166948361) (lf 8265006135112823734324) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175145189) (lf 1130533264412213352) (lf 16175145189) (lf 16175145189))) (node (node (lf 25839664226311) (lf 3457393) (lf 1153049062452035672) (lf 25839664226311)) (node (lf 1466419) (lf 819754091852234768) (lf 1466419) (lf 1466419)) (node (lf 1679561) (lf 8265105220901695832128) (lf 1679561) (lf 1679561)) (node (lf 17114718443) (lf 1153012773199069192) (lf 17114718443) (lf 17114718443))) (node (node (lf 5972877333) (lf 864780749256523806) (lf 5972877333) (lf 5972877333)) (node (lf 100617327796375) (lf 8855301933377975222302) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288969) (lf 1130494775062216712) (lf 6510288969) (lf 6510288969)) (node (lf 140204310421687) (lf 1153040261258608652) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 15503581351) (lf 1135006073083625524) (lf 15503581351) (lf 15503581351)) (node (lf 12819226783) (lf 8855401020266358947884) (lf 12819226783) (lf 12819226783)) (node (lf 1876163) (lf 1130500274499485732) (lf 1876163) (lf 1876163)) (node (lf 3326211) (lf 9076590800270807924758) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764852231) (lf 3293509) (lf 1153049059767681072) (lf 4764852231)) (node (lf 61026049810471) (lf 1135030262339436640) (lf 61026049810471) (lf 61026049810471)) (node (lf 13490495625) (lf 8855446060660679245876) (lf 13490495625) (lf 13490495625)) (node (lf 68726792478765) (lf 140754334695542) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 26939175854093) (lf 3416479) (lf 1153055660998295662) (lf 26939175854093)) (node (lf 29140480991253) (lf 1008916274136809488) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134419) (lf 8265105225299742343240) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107241) (lf 7969876220142187741192) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1212556) (lf 1144003926154002462) (lf 1212556) (lf 1212556)) (node (lf 4362543157) (lf 123155906297886) (lf 4362543157) (lf 4362543157)) (node (lf 1827027) (lf 828739305504964620) (lf 1827027) (lf 1827027)) (node (lf 2089211) (lf 8560081961807954444302) (lf 2089211) (lf 2089211))) (node (node (lf 15637880999) (lf 1135007169977540662) (lf 15637880999) (lf 15637880999)) (node (lf 12953526449) (lf 98967723868206) (lf 12953526449) (lf 12953526449)) (node (lf 7047258149) (lf 140754334040102) (lf 7047258149) (lf 7047258149)) (node (lf 3211535) (lf 9076861016248450646038) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 286731) (lf 3309861) (lf 1153030367264423972) (lf 286731)) (node (lf 3020251147) (lf 963880284506996808) (lf 3020251147) (lf 3020251147)) (node (lf 13490495621) (lf 109962840309806) (lf 13490495621) (lf 13490495621)) (node (lf 7047274567) (lf 1130537659237564472) (lf 7047274567) (lf 7047274567))) (node (node (lf 13490004101) (lf 3318163) (lf 8707908139066776682552) (lf 13490004101)) (node (lf 8781442908838841073806) (lf 810734797835190288) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12249124496039062568972) (lf 109963377180726) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 139104396091565) (lf 5534689829625983565832) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1220755) (lf 105564055535632) (lf 1220755) (lf 1220755)) (node (lf 828761849185206420) (lf 8264916051025648255006) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 65426915254295) (lf 131955086458956) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577896691) (lf 1153052355618258952) (lf 16577896691) (lf 16577896691))) (node (node (lf 1368227) (lf 1135014320024813612) (lf 1368227) (lf 1368227)) (node (lf 1466539) (lf 7896017206044386557996) (lf 1466539) (lf 1466539)) (node (lf 1827031) (lf 140754333843470) (lf 1827031) (lf 1827031)) (node (lf 141304358953199) (lf 7969669061156398088212) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 7158066364012550996100) (lf 3178801) (lf 1153040263003439142) (lf 7158066364012550996100)) (node (lf 90671650296583557193433100) (lf 1008918479804039244) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15503909063) (lf 9298239972726016966702) (lf 15503909063) (lf 15503909063)) (node (lf 16577781927) (lf 1130531063107223622) (lf 16577781927) (lf 16577781927))) (node (node (lf 42334217707533) (lf 3309929) (lf 1153056757691367492) (lf 42334217707533)) (node (lf 11216124835161333678096) (lf 11543085072) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1827015) (lf 138550679928886) (lf 1827015) (lf 1827015)) (node (lf 69826438324271) (lf 6125057697579801018376) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 100615985488007) (lf 138551552344080) (lf 100615985488007) (lf 100615985488007)) (node (lf 93696104730989123407855638) (lf 9297969747952281223198) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122609976533143) (lf 138553498501216) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549813) (lf 1153012773467504652) (lf 16980549813) (lf 16980549813))) (node (node (lf 125906229502117) (lf 1144009973803499566) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228309023) (lf 8855301941074556616748) (lf 4228309023) (lf 4228309023)) (node (lf 17248821465) (lf 792716006044074006) (lf 17248821465) (lf 17248821465)) (node (lf 141304224555201) (lf 8707908119275567382548) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 7305793455477668479024) (lf 11074117765)) (node (lf 792728653582860428) (lf 14362001475) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13490512069) (lf 9371810779537410097204) (lf 13490512069) (lf 13490512069)) (node (lf 7449976939) (lf 140754334580840) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961448981879765196810) (lf 3342709) (lf 1153055659521900632) (lf 9961448981879765196810)) (node (lf 3691405331) (lf 918834384642424848) (lf 3691405331) (lf 3691405331)) (node (lf 1974473) (lf 9371909865326282195008) (lf 1974473) (lf 1974473)) (node (lf 140203773452463) (lf 7969786148149640167432) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3825377289) (lf 918841536971112478) (lf 3825377289) (lf 3825377289)) (node (lf 135802505322663) (lf 109961766567966) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622509769) (lf 1130511267736879112) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204310192311) (lf 7969660050658608447502) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 100617059360903) (lf 864791188510081078) (lf 100617059360903) (lf 100617059360903)) (node (lf 1581121) (lf 8855446056262632734764) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 1130533259848810532) (lf 1892547) (lf 1892547)) (node (lf 3482023) (lf 7969822184643240591382) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9597689991) (lf 3227975) (lf 1153055656837546032) (lf 9597689991)) (node (lf 91277957880799342247591950) (lf 16107724912) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14564270217) (lf 131953475846196) (lf 14564270217) (lf 14564270217)) (node (lf 68727060930637) (lf 7969624018563054534664) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1224988445433233416) (lf 3359103) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64325255864357) (lf 1135019264605519888) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564352149) (lf 9371909869724328706120) (lf 14564352149) (lf 14564352149)) (node (lf 16175194345) (lf 7969885227341442498568) (lf 16175194345) (lf 16175194345))) (node (node (lf 10551960982613777399830) (lf 878300894926897196) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953526453) (lf 9298239963929923944478) (lf 12953526453) (lf 12953526453)) (node (lf 2056403) (lf 1130534357749841932) (lf 2056403) (lf 2056403)) (node (lf 14020088513050675347548) (lf 7969822180245194080270) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15637815461) (lf 918839888039215168) (lf 15637815461) (lf 15637815461)) (node (lf 565315) (lf 7896026214343152943150) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 1130511270421233712) (lf 7852564549) (lf 7852564549)) (node (lf 3457297) (lf 6789194542823244169252) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 1153051257985663012) (lf 1204357)) (node (lf 11745468587) (lf 1008916280780783688) (lf 11745468587) (lf 11745468587)) (node (lf 15369543813) (lf 9298077843139431333934) (lf 15369543813) (lf 15369543813)) (node (lf 7449927719) (lf 1130512371275055172) (lf 7449927719) (lf 7449927719))) (node (node (lf 2885804043) (lf 3473761) (lf 1153052358839484472) (lf 2885804043)) (node (lf 1450033) (lf 963857187447488528) (lf 1450033) (lf 1450033)) (node (lf 13758980237) (lf 112162400469046) (lf 13758980237) (lf 13758980237)) (node (lf 130307497500845) (lf 6789068426640514777096) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1482901) (lf 112155286855696) (lf 1482901) (lf 1482901)) (node (lf 1098979476296204436) (lf 9371720695450234617886) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 103367511432038939215151126) (lf 8855446079352376918102) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880243) (lf 7969633027961332547596) (lf 16577880243) (lf 16577880243))) (node (node (lf 29140078338053) (lf 819750800632234030) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362575925) (lf 9297969755648862617644) (lf 4362575925) (lf 4362575925)) (node (lf 1826975) (lf 792714901499109396) (lf 1826975) (lf 1826975)) (node (lf 140204310388927) (lf 6789149498030877360148) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 2483101701) (lf 3375413) (lf 1153051258119880742) (lf 2483101701)) (node (lf 90673421238057828838834188) (lf 13691543628) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1646665) (lf 9372080992216517935150) (lf 1646665) (lf 1646665)) (node (lf 13282160193960349040712) (lf 1130538759688732742) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 112711552835723) (lf 3309933) (lf 9076770970644182138950) (lf 112711552835723)) (node (lf 12953460911) (lf 864786790262095888) (lf 12953460911) (lf 12953460911)) (node (lf 1826959) (lf 109964048269376) (lf 1826959) (lf 1826959)) (node (lf 13503584177088541540398) (lf 8707601867903835865096) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 819742003734659206) (lf 774708756708950046) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107957911) (lf 7896026205547059920926) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571222) (lf 139654083887216) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975260759) (lf 1153018271025725452) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 56628540203047) (lf 900818886352986164) (lf 56628540203047) (lf 56628540203047)) (node (lf 8523341855) (lf 8265042159511796252716) (lf 8523341855) (lf 8523341855)) (node (lf 827459) (lf 1130512368188047382) (lf 827459) (lf 827459)) (node (lf 9482770506746634698944) (lf 6493992586751244533782) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 13221798021) (lf 3473729) (lf 7969885249331675054128) (lf 13221798021)) (node (lf 1062946280693858444) (lf 1144031964036055126) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14564270279) (lf 8265060178308352278580) (lf 14564270279) (lf 14564270279)) (node (lf 15906726059) (lf 1108015258960576620) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671480971) (lf 3252619) (lf 9076861061328427384936) (lf 10671480971)) (node (lf 12148170899) (lf 1144014369366392848) (lf 12148170899) (lf 12148170899)) (node (lf 16175079625) (lf 9371954901322555981888) (lf 16175079625) (lf 16175079625)) (node (lf 1974385) (lf 1153018270757289992) (lf 1974385) (lf 1974385))) (node (node (lf 1261038683465875464) (lf 1008913529518686238) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 9076653869361651925142) (lf 112160789856286) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761931) (lf 1130533257969762312) (lf 761931) (lf 761931)) (node (lf 1144050111280234678) (lf 1153003977508569102) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 11879637157) (lf 963877534855512118) (lf 11879637157) (lf 11879637157)) (node (lf 11806208975238779568176) (lf 131952938975276) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925283) (lf 1130511269750145062) (lf 1925283) (lf 1925283)) (node (lf 3178761) (lf 9076626829067826954262) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134610055) (lf 3424585) (lf 8560172056890246201400) (lf 10134610055)) (node (lf 97318524510351) (lf 1144046257687216240) (lf 97318524510351) (lf 97318524510351)) (node (lf 1663051) (lf 139650057355316) (lf 1663051) (lf 1663051)) (node (lf 68726792429613) (lf 6051171642093026263048) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1543675923) (lf 3506559) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 1144037459110920208) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443449541) (lf 9372026963314640552008) (lf 16443449541) (lf 16443449541)) (node (lf 16175177961) (lf 9002902895471056437256) (lf 16175177961) (lf 16175177961))) (node (node (lf 14966579351) (lf 900827139401121836) (lf 14966579351) (lf 14966579351)) (node (lf 499755) (lf 9372080983420424912926) (lf 499755) (lf 499755)) (node (lf 8389402717) (lf 1130485979371716622) (lf 8389402717) (lf 8389402717)) (node (lf 114852565098911132447113276) (lf 1153029266276384782) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12416589961) (lf 1008913531800387648) (lf 12416589961) (lf 12416589961)) (node (lf 1614019) (lf 9297978763947629002798) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 1130533260654116912) (lf 16443580645) (lf 16443580645)) (node (lf 3424531) (lf 8560081973902582349860) (lf 3424531) (lf 3424531))))) (node (node (node (node (lf 1204359) (lf 3375405) (lf 7969786164642314584102) (lf 1204359)) (node (lf 15772016811) (lf 13422362691) (lf 15772016811) (lf 15772016811)) (node (lf 12027736550504451858498) (lf 117659421818926) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040927463) (lf 1130533261996294212) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476787339) (lf 3162467) (lf 1153030369411907652) (lf 11476787339)) (node (lf 35737416622097) (lf 1144001175226662928) (lf 35737416622097) (lf 35737416622097)) (node (lf 15906480325) (lf 117659958689846) (lf 15906480325) (lf 15906480325)) (node (lf 8855504637150434525356) (lf 8781316786604770230280) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5838659603) (lf 123156241842192) (lf 5838659603) (lf 5838659603)) (node (lf 31339772698647) (lf 8264925058224903012382) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653084887) (lf 131955757547606) (lf 135804653084887) (lf 135804653084887)) (node (lf 68727329415221) (lf 1153002877862707212) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10773348927598900822020) (lf 963865988708352046) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8389107765) (lf 7527091331768779194412) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348696) (lf 1130512368053829652) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9408965512754617893054) (lf 1153018271562596372) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2483200005) (lf 3408183) (lf 7305739412282139934768) (lf 2483200005)) (node (lf 130304007577771) (lf 1135019264605519939) (lf 130304007577771) (lf 130304007577771)) (node (lf 57730333745223) (lf 8855256909476329340980) (lf 57730333745223) (lf 57730333745223)) (node (lf 1621357445551800392) (lf 1130534362850115672) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 13758734477) (lf 3285391) (lf 1153051260267364422) (lf 13758734477)) (node (lf 16174686381) (lf 1080959575597105168) (lf 16174686381) (lf 16174686381)) (node (lf 16040681615) (lf 8855355995265201438784) (lf 16040681615) (lf 16040681615)) (node (lf 132507192058031) (lf 6494001586253917896712) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 963870386419851398) (lf 878297595452440606) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 135802505339063) (lf 9371765731446508404766) (lf 135802505339063) (lf 135802505339063)) (node (lf 1777753) (lf 1130481580922486792) (lf 1777753) (lf 1777753)) (node (lf 69826975031351) (lf 9076626823570268815372) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10847144912192639614982) (lf 1008905283517022260) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 17114341567) (lf 8265060173910305767468) (lf 17114341567) (lf 17114341567)) (node (lf 106994141370981130044981282) (lf 1130534358420930582) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3187075) (lf 7231916392896497319958) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617319431) (lf 3178821) (lf 1153030368069730352) (lf 2617319431)) (node (lf 26941189316623) (lf 15033172003) (lf 26941189316623) (lf 26941189316623)) (node (lf 119310502125705) (lf 8855401024664405458996) (lf 119310502125705) (lf 119310502125705)) (node (lf 1941613) (lf 1130538762373087342) (lf 1941613) (lf 1941613))) (node (node (lf 11745222791) (lf 3187075) (lf 1153052362329145452) (lf 11745222791)) (node (lf 16308920467) (lf 12885426192) (lf 16308920467) (lf 16308920467)) (node (lf 1761491) (lf 139650862661696) (lf 1761491) (lf 1761491)) (node (lf 62129722695729) (lf 8560117987306438590472) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1261056277933621256) (lf 13087522846) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1515577) (lf 117658348077086) (lf 1515577) (lf 1515577)) (node (lf 1007711) (lf 140754333794312) (lf 1007711) (lf 1007711)) (node (lf 1024123) (lf 1153012773601722382) (lf 1024123) (lf 1024123))) (node (node (lf 12416589991) (lf 12215148598) (lf 12416589991) (lf 12416589991)) (node (lf 1441187618913452080) (lf 139649520484396) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1876069) (lf 1130533259983028262) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 1153030366324899862) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13356032135) (lf 3490125) (lf 8560181064089500958776) (lf 13356032135)) (node (lf 131403519221927) (lf 16913031292) (lf 131403519221927) (lf 131403519221927)) (node (lf 13758980235) (lf 7896071254737473241142) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091627) (lf 7231763262812585050120) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12013707411) (lf 107212987154448) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025331) (lf 16912449552) (lf 134702591025331) (lf 134702591025331)) (node (lf 134154915823812) (lf 8855401037858544992332) (lf 134154915823812) (lf 134154915823812)) (node (lf 16175177905) (lf 8707836055084459556872) (lf 16175177905) (lf 16175177905))) (node (node (lf 1581215) (lf 1008900880973979692) (lf 1581215) (lf 1581215)) (node (lf 516139) (lf 8264925065921484406828) (lf 516139) (lf 516139)) (node (lf 8523620447) (lf 1130511268139532302) (lf 8523620447) (lf 8523620447)) (node (lf 140754468946156) (lf 1153040261392826382) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 828759099600830600) (lf 12885450816) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1613893) (lf 7896071250339426730030) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 140749299908635) (lf 15906676933) (lf 15906676933)) (node (lf 3408159) (lf 9076590807967389319204) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 90119) (lf 3195173) (lf 7969885242734605287460) (lf 90119)) (node (lf 1044936280432214152) (lf 918844280247222339) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 11953940561512599404548) (lf 9371810776238875213870) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1892455) (lf 1130531062167699512) (lf 1892455) (lf 1892455))) (node (node (lf 4899086345) (lf 3277145) (lf 8707836081472738623544) (lf 4899086345)) (node (lf 131403384938639) (lf 1144052856904466556) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551661581) (lf 9371810780636921724982) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091621) (lf 8781289765007005958152) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3556941843) (lf 98966985670672) (lf 3556941843) (lf 3556941843)) (node (lf 134702591025317) (lf 7084324430306089467934) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 123158993305676) (lf 1761367) (lf 1761367)) (node (lf 9445818464107210014896) (lf 9076861008551869251592) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 303139) (lf 11543273516) (lf 303139) (lf 303139)) (node (lf 1564851) (lf 6715425585324827770924) (lf 1564851) (lf 1564851)) (node (lf 15101321431) (lf 1130534357884059662) (lf 15101321431) (lf 15101321431)) (node (lf 14093884496544902398014) (lf 1153056754067488782) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1597579) (lf 3408175) (lf 7969885243834116915238) (lf 1597579)) (node (lf 59926672416805) (lf 963882476215304259) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430052551) (lf 9298167915131978907694) (lf 14430052551) (lf 14430052551)) (node (lf 16040911047) (lf 140750642700356) (lf 16040911047) (lf 16040911047))) (node (node (lf 24740152582155) (lf 3342691) (lf 1153051260133146692) (lf 24740152582155)) (node (lf 62125695672337) (lf 918828887084204048) (lf 62125695672337) (lf 62125695672337)) (node (lf 1663175) (lf 9371954895824997842998) (lf 1663175) (lf 1663175)) (node (lf 62129856929839) (lf 7305586267904576503816) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 100615985488019) (lf 1597456) (lf 100615985488019) (lf 100615985488019)) (node (lf 65424633159703) (lf 7527082316872943042590) (lf 65424633159703) (lf 65424633159703)) (node (lf 118211661586583) (lf 131956428636256) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443662517) (lf 7305649320498383061004) (lf 16443662517) (lf 16443662517))) (node (node (lf 15369412773) (lf 11677491246) (lf 15369412773) (lf 15369412773)) (node (lf 4362592287) (lf 7527136367765052981292) (lf 4362592287) (lf 4362592287)) (node (lf 1843423) (lf 1130537656821645332) (lf 1843423) (lf 1843423)) (node (lf 141304358904001) (lf 8781478922788425629716) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 11074084997) (lf 3473723) (lf 9002839867066505691184) (lf 11074084997)) (node (lf 130304007577765) (lf 1080981565829988387) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259970569) (lf 8855301945472603127860) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241481) (lf 1130534363923857512) (lf 15638241481) (lf 15638241481))) (node (node (lf 25840603766799) (lf 3482023) (lf 9076861052532334362712) (lf 25840603766799)) (node (lf 3691421747) (lf 1080962874132037648) (lf 3691421747) (lf 3691421747)) (node (lf 1843405) (lf 8855401031261475225664) (lf 1843405) (lf 1843405)) (node (lf 140203773485231) (lf 6789194527430081380360) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3825393673) (lf 900806791725080606) (lf 3825393673) (lf 3825393673)) (node (lf 135801968418983) (lf 105563719991326) (lf 135801968418983) (lf 135801968418983)) (node (lf 1549291054346977352) (lf 792708304429342728) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 135805995245751) (lf 9076861010750892507148) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12282290311) (lf 1135006070465912884) (lf 12282290311) (lf 12282290311)) (node (lf 17114325167) (lf 117659287601196) (lf 17114325167) (lf 17114325167)) (node (lf 1876131) (lf 1130511269615927332) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 1153018271696814102) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617434119) (lf 3342661) (lf 9076861030542101807152) (lf 2617434119)) (node (lf 61026049777679) (lf 1144037463741677664) (lf 61026049777679) (lf 61026049777679)) (node (lf 119310502109321) (lf 123157382692916) (lf 119310502109321) (lf 119310502109321)) (node (lf 59930564993069) (lf 5239505895649074839560) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 26939175854089) (lf 3473789) (lf 1153056760509939822) (lf 26939175854089)) (node (lf 64324987412517) (lf 13422362640) (lf 64324987412517) (lf 64324987412517)) (node (lf 16309182611) (lf 8855401035659521736776) (lf 16309182611) (lf 16309182611)) (node (lf 141303419363565) (lf 8560172030501967134728) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1302559) (lf 1144021518340046878) (lf 1302559) (lf 1302559)) (node (lf 106115288719541) (lf 9298167906335885885470) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827019) (lf 1130512367516958732) (lf 1827019) (lf 1827019)) (node (lf 2056435) (lf 1153018271159943182) (lf 2056435) (lf 2056435))) (node (node (lf 15637733513) (lf 1144014371850010678) (lf 15637733513) (lf 15637733513)) (node (lf 17248559289) (lf 9371756733043346669614) (lf 17248559289) (lf 17248559289)) (node (lf 7852630117) (lf 828759092217905179) (lf 7852630117) (lf 7852630117)) (node (lf 3244303) (lf 1153052356557783062) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326245) (lf 1153040262869221412) (lf 77978150488493595035746308)) (node (lf 7181017131) (lf 1008916274136809507) (lf 7181017131) (lf 7181017131)) (node (lf 125907571875973) (lf 7896125293534955274286) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274535) (lf 1130538758749208632) (lf 7047274535) (lf 7047274535))) (node (node (lf 109960357789828) (lf 3375457) (lf 1153049060304551992) (lf 109960357789828)) (node (lf 8781505959783715651726) (lf 819741997224149008) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12249124504285601153036) (lf 7896125297933001785398) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132507057627309) (lf 6051198663690790535176) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12147925139) (lf 105557613084688) (lf 12147925139) (lf 12147925139)) (node (lf 1098979476296319140) (lf 8855211861385427648542) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 65426780905495) (lf 9298239989218691383372) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662547) (lf 1153055654153191432) (lf 16443662547) (lf 16443662547))) (node (node (lf 1400995) (lf 1144008874291871788) (lf 1400995) (lf 1400995)) (node (lf 2056371) (lf 8264952087519248678956) (lf 2056371) (lf 2056371)) (node (lf 17114587351) (lf 1130485979774369812) (lf 17114587351) (lf 17114587351)) (node (lf 141304358953183) (lf 1153003977911222292) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1089541) (lf 3211569) (lf 8707908129171172032550) (lf 1089541)) (node (lf 90673421238059478307651620) (lf 1080976071694614604) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430036103) (lf 9372026949020989390894) (lf 14430036103) (lf 14430036103)) (node (lf 15503777959) (lf 1130533262130511942) (lf 15503777959) (lf 15503777959))) (node (node (lf 81000834017446539126980612) (lf 3342697) (lf 8560262136579375169606) (lf 81000834017446539126980612)) (node (lf 11879702701) (lf 1135001672419213328) (lf 11879702701) (lf 11879702701)) (node (lf 1958087) (lf 139650191573046) (lf 1958087) (lf 1958087)) (node (lf 69826438291503) (lf 6493992579054663139336) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 118208171532423) (lf 139648916504592) (lf 118208171532423) (lf 118208171532423)) (node (lf 93696104703966975552176150) (lf 9371756724247253647390) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804116066455) (lf 139653010145376) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443547829) (lf 6789194529629104635916) (lf 16443547829) (lf 16443547829))) (node (node (lf 8412526040113556504708) (lf 819754099167117364) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523341879) (lf 105564659515436) (lf 8523341879) (lf 8523341879)) (node (lf 2105569) (lf 1130500273559961622) (lf 2105569) (lf 2105569)) (node (lf 1157564759124345056) (lf 1153049057888632852) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 13221601413) (lf 3375425) (lf 7969876242132420296752) (lf 13221601413)) (node (lf 1062946280693907620) (lf 14362894422) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119310502125765) (lf 8265042163909842763828) (lf 119310502125765) (lf 119310502125765)) (node (lf 109412288176133265261412394) (lf 1130534364192292972) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 9961448981879765196806) (lf 3162487) (lf 1153056759033544792) (lf 9961448981879765196806)) (node (lf 7717969971) (lf 1080963973643681808) (lf 7717969971) (lf 7717969971)) (node (lf 1974497) (lf 8855446067257749012544) (lf 1974497) (lf 1974497)) (node (lf 16040911023) (lf 8707655911099364409352) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972860937) (lf 963859941058854942) (lf 5972860937) (lf 5972860937)) (node (lf 135801968320663) (lf 7896125284738862252062) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159866687688) (lf 1130512367248523272) (lf 123159866687688) (lf 123159866687688)) (node (lf 135805189939383) (lf 6493929531958414721038) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 127005875364007) (lf 900827140072210486) (lf 127005875364007) (lf 127005875364007)) (node (lf 35738356228145) (lf 123156845821996) (lf 35738356228145) (lf 35738356228145)) (node (lf 1892515) (lf 140754334023716) (lf 1892515) (lf 1892515)) (node (lf 3514795) (lf 8560117995003019984918) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134560903) (lf 3260743) (lf 1153056756349190192) (lf 10134560903)) (node (lf 91277957943850287122169870) (lf 1135039058432458864) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15638012041) (lf 9298239976024551850036) (lf 15638012041) (lf 15638012041)) (node (lf 68727060930605) (lf 8707493781512778776584) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1225005488064806924) (lf 3383707) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 64325255864341) (lf 1144026463994478608) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443400389) (lf 8855446071655795523656) (lf 16443400389) (lf 16443400389)) (node (lf 17248952559) (lf 8560181037701221892104) (lf 17248952559) (lf 17248952559))) (node (node (lf 10551960982613777399822) (lf 819749701120606252) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 105565532897460) (lf 9372026940224896368670) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056395) (lf 1130537656284774412) (lf 2056395) (lf 2056395)) (node (lf 14020088513050675347516) (lf 8707691943194918322190) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12416491657) (lf 918839882200670272) (lf 12416491657) (lf 12416491657)) (node (lf 581699) (lf 8264961095818015064110) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 1130512369932877872) (lf 7852564517) (lf 7852564517)) (node (lf 3490065) (lf 7231916400593078714404) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1335429) (lf 3260711) (lf 1153052357497307172) (lf 1335429)) (node (lf 11611234443) (lf 1080973869248479267) (lf 11611234443) (lf 11611234443)) (node (lf 8412634141899923931268) (lf 9371864819434403758126) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798663) (lf 972885277557686299) (lf 7986798663) (lf 7986798663))) (node (node (lf 9597722763) (lf 3490145) (lf 1153056756886061112) (lf 9597722763)) (node (lf 35737416622125) (lf 1080950779503951888) (lf 35737416622125) (lf 35737416622125)) (node (lf 130305886871749) (lf 9298077847537477845046) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127393965) (lf 7305577260705321746440) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12147925125) (lf 112163272884240) (lf 12147925125) (lf 12147925125)) (node (lf 1499191) (lf 6715398556030482104350) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215052822) (lf 123159664394326) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16309182643) (lf 1152999579327774732) (lf 16309182643) (lf 16309182643))) (node (node (lf 10773132750418740527108) (lf 864786796906020910) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4362575917) (lf 9371756731943835041836) (lf 4362575917) (lf 4362575917)) (node (lf 17114587295) (lf 1130500273425743892) (lf 17114587295) (lf 17114587295)) (node (lf 9445881521099734106334) (lf 6789194534027151147028) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4630585349) (lf 3391797) (lf 1153052357631524902) (lf 4630585349)) (node (lf 90673421238059478307602444) (lf 13690830915) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 48933166964805) (lf 7084369478396991160372) (lf 48933166964805) (lf 48933166964805)) (node (lf 1621357445551800420) (lf 140754334302278) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 11610988677) (lf 3162479) (lf 1153040265150922822) (lf 11610988677)) (node (lf 16174686383) (lf 918829986595848208) (lf 16174686383) (lf 16174686383)) (node (lf 1958031) (lf 9371846814931498893376) (lf 1958031) (lf 1958031)) (node (lf 16175194347) (lf 8781388844198808289288) (lf 16175194347) (lf 16175194347))) (node (node (lf 963857191810515078) (lf 774706001822973982) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 135802102669491) (lf 8264961087021922041886) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076770979996205891734) (lf 9372081028500401651824) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69826975260727) (lf 7305739392490930634764) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10846928735012479320070) (lf 918833285130903604) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12953575607) (lf 109962706092076) (lf 12953575607) (lf 12953575607)) (node (lf 876647) (lf 1130522263792844822) (lf 876647) (lf 876647)) (node (lf 1157564758318907584) (lf 1153011674626949142) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 1105927) (lf 3506497) (lf 8707755012281399296048) (lf 1105927)) (node (lf 1433647) (lf 1080987066810892384) (lf 1433647) (lf 1433647)) (node (lf 15638012103) (lf 112162266251316) (lf 15638012103) (lf 15638012103)) (node (lf 16040943787) (lf 1130538762238869612) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745222795) (lf 3277175) (lf 1153051262549065832) (lf 11745222795)) (node (lf 16308936883) (lf 918839882200645648) (lf 16308936883) (lf 16308936883)) (node (lf 131956429390024) (lf 131954281152576) (lf 131956429390024) (lf 131956429390024)) (node (lf 62129856946281) (lf 7231952413996934955016) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1261056275651919880) (lf 1080953531370700830) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 9076626847213796245654) (lf 9298077834343338311710) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761883) (lf 1130534357481406472) (lf 761883) (lf 761883)) (node (lf 1112522164304265398) (lf 6493992582353198022670) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12416508069) (lf 1008906383028650038) (lf 12416508069) (lf 12416508069)) (node (lf 1441187619047702584) (lf 9298239971626505338924) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990851) (lf 1130512369261789222) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 1153022669743390742) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208351879) (lf 3457353) (lf 8707746009480191049784) (lf 11208351879)) (node (lf 131403519221931) (lf 1144046255204073539) (lf 131403519221931) (lf 131403519221931)) (node (lf 7181279307) (lf 9372080995515052818484) (lf 7181279307) (lf 7181279307)) (node (lf 59930162339885) (lf 6124958618387998687240) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 3422724115) (lf 3539327) (lf 3422724115) (lf 3422724115)) (node (lf 93091568025198314593337364) (lf 16107044880) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564237461) (lf 138551887888456) (lf 14564237461) (lf 14564237461)) (node (lf 132507057856689) (lf 9076689871766028861448) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12819095695) (lf 918841537910636588) (lf 12819095695) (lf 12819095695)) (node (lf 499739) (lf 6641611587432091074604) (lf 499739) (lf 499739)) (node (lf 8389369933) (lf 1130494775464869902) (lf 8389369933) (lf 8389369933)) (node (lf 141304224719085) (lf 7969885230639977381902) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15637881009) (lf 1080969471201902627) (lf 15637881009) (lf 15637881009)) (node (lf 1630403) (lf 9371765740242601426990) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 1130534360165761072) (lf 15638241477) (lf 15638241477)) (node (lf 3277077) (lf 8707655926492527198244) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335431) (lf 3391789) (lf 1153018272770555942) (lf 1335431)) (node (lf 8633859947400709554314) (lf 13423370312) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12027664485213765386246) (lf 9298122879135705120814) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16577798375) (lf 1130534361507938372) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624270987) (lf 3195235) (lf 8560262135479863541828) (lf 13624270987)) (node (lf 62126769446959) (lf 783720896249823248) (lf 62126769446959) (lf 62126769446959)) (node (lf 13758931085) (lf 9371909859828724056118) (lf 13758931085) (lf 13758931085)) (node (lf 9298240007368015970476) (lf 1153002877594271752) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3691241495) (lf 131952334995472) (lf 3691241495) (lf 3691241495)) (node (lf 65424767508519) (lf 8855220868584682405918) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415303) (lf 9298239994716249522262) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329300533) (lf 6789077436038792790028) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12148121765) (lf 1008901984982138926) (lf 12148121765) (lf 12148121765)) (node (lf 8389107757) (lf 7896026213243641315372) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401457348696) (lf 1130522263658627092) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304359002353) (lf 7231952420594004721684) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 4630683653) (lf 3424567) (lf 7969822198936891752496) (lf 4630683653)) (node (lf 95119232770189) (lf 1135019269370642508) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933166964745) (lf 100067638165556) (lf 48933166964745) (lf 48933166964745)) (node (lf 1621357445551784008) (lf 1130537661385048152) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 918828891447050372) (lf 3342703) (lf 1153052359779008582) (lf 918828891447050372)) (node (lf 132504104607917) (lf 11677319184) (lf 132504104607917) (lf 132504104607917)) (node (lf 14966907023) (lf 112163071557696) (lf 14966907023) (lf 14966907023)) (node (lf 17114734831) (lf 7305658325498614562824) (lf 17114734831) (lf 17114734831))) (node (node (lf 7896026205551422750854) (lf 810737553727979550) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107859607) (lf 7527136360068471586846) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348809) (lf 1130484879457419272) (lf 53332287348809) (lf 53332287348809)) (node (lf 13798732086116386390102) (lf 1153022669072302092) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 88859811120685952352403462) (lf 12080930868) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819292335) (lf 112161729380396) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 1130537656955863062) (lf 1892581) (lf 1892581)) (node (lf 3195139) (lf 7305703369191469744150) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764803079) (lf 3195205) (lf 8781623053369664536624) (lf 4764803079)) (node (lf 61026184060967) (lf 15033720928) (lf 61026184060967) (lf 61026184060967)) (node (lf 128106595147913) (lf 117659824472116) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930667) (lf 140754334629998) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11745353871) (lf 3219847) (lf 9076897092324469669996) (lf 11745353871)) (node (lf 8929043885775664726162) (lf 1135012667535654928) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1990867) (lf 9372081002112122585152) (lf 1990867) (lf 1990867)) (node (lf 1657386792662171696) (lf 9076626821371245559816) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 253979) (lf 1134996726899245086) (lf 253979) (lf 253979)) (node (lf 35737953558581) (lf 9298122870339612098590) (lf 35737953558581) (lf 35737953558581)) (node (lf 778267) (lf 1130484879725854732) (lf 778267) (lf 778267)) (node (lf 1040507) (lf 6789194530728616263694) (lf 1040507) (lf 1040507))) (node (node (lf 11879637129) (lf 12214362166) (lf 11879637129) (lf 11879637129)) (node (lf 12953575609) (lf 9372080991117006307372) (lf 12953575609) (lf 12953575609)) (node (lf 7315726437) (lf 1130534359494672422) (lf 7315726437) (lf 7315726437)) (node (lf 3178765) (lf 8781623039076013375510) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7305658333200028598407) (lf 3539277) (lf 8707755016679445807160) (lf 7305658333200028598407)) (node (lf 96218744414351) (lf 17046986878) (lf 96218744414351) (lf 96218744414351)) (node (lf 1925323) (lf 8265006136212335362102) (lf 1925323) (lf 1925323)) (node (lf 132507057873069) (lf 7305550239107557474312) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12013723795) (lf 94568939094032) (lf 12013723795) (lf 12013723795)) (node (lf 99517816152213) (lf 17046683664) (lf 99517816152213) (lf 99517816152213)) (node (lf 118761350267028) (lf 117661435084876) (lf 118761350267028) (lf 118761350267028)) (node (lf 17248952553) (lf 8781623031379431981064) (lf 17248952553) (lf 17248952553))) (node (node (lf 1843359) (lf 1008913530458210348) (lf 1843359) (lf 1843359)) (node (lf 516123) (lf 8855220876281263800364) (lf 516123) (lf 516123)) (node (lf 6510338079) (lf 1130512367651176462) (lf 6510338079) (lf 6510338079)) (node (lf 139105000128748) (lf 8707908115977032499214) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 1044936280432230564) (lf 13087801408) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 11953940561512800755778) (lf 8265006131814288850990) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15906676901) (lf 140754334122032) (lf 15906676901) (lf 15906676901)) (node (lf 3440927) (lf 1153018272636338212) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 548871) (lf 3227941) (lf 8707755005684329529380) (lf 548871)) (node (lf 1400875) (lf 918844288233209928) (lf 1400875) (lf 1400875)) (node (lf 13758963909) (lf 7896107279136445759534) (lf 13758963909) (lf 13758963909)) (node (lf 7449944167) (lf 1130533261190987832) (lf 7449944167) (lf 7449944167))) (node (node (lf 9740205138888510980100) (lf 3359067) (lf 9076770962947600744504) (lf 9740205138888510980100)) (node (lf 7010555477762724118670) (lf 774706000279355408) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12249124504285601153092) (lf 8265042165009354391606) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 132507057823917) (lf 9002650693891923230728) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1243022085866012676) (lf 98960543219728) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 134702591025301) (lf 7527046288075924013086) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426915254343) (lf 9298167931624653324364) (lf 65426915254343) (lf 65426915254343)) (node (lf 1990771) (lf 1153051256106614792) (lf 1990771) (lf 1990771))) (node (node (lf 319523) (lf 13087637548) (lf 319523) (lf 319523)) (node (lf 1564843) (lf 7084360466799689891884) (lf 1564843) (lf 1564843)) (node (lf 1843423) (lf 1130537656418992142) (lf 1843423) (lf 1843423)) (node (lf 14093884496544365527102) (lf 6493929535256949604372) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1335443) (lf 3457327) (lf 1153030367398641702) (lf 1335443)) (node (lf 59926672416781) (lf 1008918473160097827) (lf 59926672416781) (lf 59926672416781)) (node (lf 127008023060679) (lf 9371954891426951331886) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911015) (lf 140754334285892) (lf 16040911015) (lf 16040911015))) (node (node (lf 24740152582149) (lf 3178857) (lf 1153052359644790852) (lf 24740152582149)) (node (lf 62126769446929) (lf 963864884028997648) (lf 62126769446929) (lf 62126769446929)) (node (lf 1958091) (lf 131953610063926) (lf 1958091) (lf 1958091)) (node (lf 69826572574823) (lf 7969669054559328321544) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 118208171532435) (lf 138549404860432) (lf 118208171532435) (lf 118208171532435)) (node (lf 93694038668630720082395158) (lf 8264952079822667284510) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116164759) (lf 9298240000213807661152) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980549861) (lf 1153011673955860492) (lf 16980549861) (lf 16980549861))) (node (node (lf 15369281669) (lf 13087653934) (lf 15369281669) (lf 15369281669)) (node (lf 8523358271) (lf 7896071249239915102252) (lf 8523358271) (lf 8523358271)) (node (lf 17248821465) (lf 140754333892628) (lf 17248821465) (lf 17248821465)) (node (lf 141304224686305) (lf 1153022669609173012) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 13221568645) (lf 3506491) (lf 9076626843361478115376) (lf 13221568645)) (node (lf 130304007577741) (lf 14362001443) (lf 130304007577741) (lf 130304007577741)) (node (lf 57730333745161) (lf 105565196386356) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175145161) (lf 1130537662458789992) (lf 16175145161) (lf 16175145161))) (node (node (lf 81604190059559036492267526) (lf 3178869) (lf 1153051261475323992) (lf 81604190059559036492267526)) (node (lf 3557187603) (lf 12080021520) (lf 3557187603) (lf 3557187603)) (node (lf 1974477) (lf 117660629778496) (lf 1974477) (lf 1974477)) (node (lf 16040943791) (lf 7231916385199915925512) (lf 16040943791) (lf 16040943791))) (node (node (lf 5972877321) (lf 918823944785068062) (lf 5972877321) (lf 5972877321)) (node (lf 135801968418967) (lf 9298023791147809767454) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101272279) (lf 1130500272620437512) (lf 15101272279) (lf 15101272279)) (node (lf 140204310323415) (lf 1153052355886694412) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 15503646887) (lf 1144013272338382900) (lf 15503646887) (lf 15503646887)) (node (lf 17114325151) (lf 9298122878036193493036) (lf 17114325151) (lf 17114325151)) (node (lf 1925351) (lf 1130512369127571492) (lf 1925351) (lf 1925351)) (node (lf 3416479) (lf 7231952421693516349462) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4764917767) (lf 3162439) (lf 1153051258790969392) (lf 4764917767)) (node (lf 91276186993368266130636814) (lf 16107462768) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128106595131529) (lf 9298167918430513791028) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930661) (lf 6493884492663606050824) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 26939175837705) (lf 3506557) (lf 26939175837705) (lf 26939175837705)) (node (lf 33538930286629) (lf 1080976068271767568) (lf 33538930286629) (lf 33538930286629)) (node (lf 14564352197) (lf 117661166649416) (lf 14564352197) (lf 14564352197)) (node (lf 16175194349) (lf 8707745983091911983112) (lf 16175194349) (lf 16175194349))) (node (node (lf 10551816850382935736334) (lf 783720904101576748) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12416639157) (lf 9371954882630858309662) (lf 12416639157) (lf 12416639157)) (node (lf 2056415) (lf 1130531059214909452) (lf 2056415) (lf 2056415)) (node (lf 2056427) (lf 7231952417295469838350) (lf 2056427) (lf 2056427))) (node (node (lf 12416589989) (lf 900825483422752832) (lf 12416589989) (lf 12416589989)) (node (lf 17248559281) (lf 7084369475098456277038) (lf 17248559281) (lf 17248559281)) (node (lf 7315693637) (lf 828759096714264624) (lf 7315693637) (lf 7315693637)) (node (lf 3375377) (lf 6494001601647080685604) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 8707908128071660404772) (lf 1106053)) (node (lf 3154468875) (lf 1008916278633300040) (lf 3154468875) (lf 3154468875)) (node (lf 15369609413) (lf 8265060175009817395246) (lf 15369609413) (lf 15369609413)) (node (lf 7986864231) (lf 140749836845083) (lf 7986864231) (lf 7986864231))) (node (node (lf 1138699) (lf 3408225) (lf 9076861034940148318264) (lf 1138699)) (node (lf 8781505959783715618958) (lf 900806791724777488) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12249124504285601103884) (lf 8265060179407863906358) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 139104127590605) (lf 6124985639985762959368) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12147925125) (lf 109964249595920) (lf 12147925125) (lf 12147925125)) (node (lf 1098979476296319124) (lf 94568603549726) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 103367511432038939215151174) (lf 138552156323916) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443662515) (lf 1153056753664835592) (lf 16443662515) (lf 16443662515))) (node (node (lf 1466531) (lf 1144021519279570988) (lf 1466531) (lf 1466531)) (node (lf 2056363) (lf 8855247897879028072492) (lf 2056363) (lf 2056363)) (node (lf 14967038111) (lf 1130493676355878932) (lf 14967038111) (lf 14967038111)) (node (lf 141304358887647) (lf 6493992585651732906004) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 872488965) (lf 3244337) (lf 8781713119864653971494) (lf 872488965)) (node (lf 90673421184014633310388236) (lf 1080976068271767619) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15503777927) (lf 138550143057966) (lf 15503777927) (lf 15503777927)) (node (lf 9076870068535266164902) (lf 1130534361642156102) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11610988683) (lf 3359083) (lf 8707836089169320017990) (lf 11610988683)) (node (lf 106114751783085) (lf 1144008871808172048) (lf 106114751783085) (lf 106114751783085)) (node (lf 1630351) (lf 9372080996614564446262) (lf 1630351) (lf 1630351)) (node (lf 13503521126143666995246) (lf 7305649318299359805448) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118209782210711) (lf 139646432993296) (lf 118209782210711) (lf 118209782210711)) (node (lf 93696104730989123407757334) (lf 7084369466302363254814) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061571270) (lf 9372081019704308629600) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135041812513980596) (lf 7305703363693911605260) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1368103) (lf 819754092724666420) (lf 1368103) (lf 1368103)) (node (lf 4228243487) (lf 9371810775139363586092) (lf 4228243487) (lf 4228243487)) (node (lf 843877) (lf 1130504671606538262) (lf 843877) (lf 843877)) (node (lf 1157564759124345024) (lf 9076861015148939018260) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 11074183301) (lf 3408193) (lf 8781532981377116962864) (lf 11074183301)) (node (lf 1062946280693907596) (lf 1135024764781297750) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 128106595147973) (lf 109963242962996) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 1130537662727225452) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961448981879698046982) (lf 3211639) (lf 8781713156148537688168) (lf 9961448981879698046982)) (node (lf 92487031301390908245950482) (lf 12214255632) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16174915785) (lf 123158187999296) (lf 16174915785) (lf 16174915785)) (node (lf 17114718383) (lf 8781442887394336833544) (lf 17114718383) (lf 17114718383))) (node (node (lf 5973155861) (lf 963857187447791646) (lf 5973155861) (lf 5973155861)) (node (lf 7010591510958326464662) (lf 8265060166213724373022) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778333) (lf 1130522262853320712) (lf 778333) (lf 778333)) (node (lf 1144050111280365782) (lf 6789077437138304417806) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 127005875298439) (lf 918834384642424867) (lf 127005875298439) (lf 127005875298439)) (node (lf 35738222010417) (lf 9298167914032467279916) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990891) (lf 1130500274633703462) (lf 1990891) (lf 1990891)) (node (lf 3547567) (lf 8707691947592964833302) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3293511) (lf 7305793459875714990136) (lf 11208302727)) (node (lf 91277957943850287122137102) (lf 1135039055815114819) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128107668906121) (lf 9372026952319524274228) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129722466349) (lf 1152998479547695112) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1225005488064806920) (lf 3408255) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 64324987297813) (lf 14362001424) (lf 64324987297813) (lf 64324987297813)) (node (lf 14161584277) (lf 123158724870216) (lf 14161584277) (lf 14161584277)) (node (lf 16175194289) (lf 8707754990291166740488) (lf 16175194289) (lf 16175194289))) (node (node (lf 10671546511) (lf 864785697394393132) (lf 10671546511) (lf 10671546511)) (node (lf 516157) (lf 138549069316126) (lf 516157) (lf 516157)) (node (lf 137453853360330) (lf 140754333827084) (lf 137453853360330) (lf 137453853360330)) (node (lf 14020088513050675216444) (lf 9076626824669780443150) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 15637880997) (lf 963875879145463872) (lf 15637880997) (lf 15637880997)) (node (lf 614467) (lf 8855256906177794457646) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 1130522265537675312) (lf 6778560549) (lf 6778560549)) (node (lf 3522833) (lf 7305703376888051138596) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 6789194543922755797030) (lf 1597573)) (node (lf 15772000427) (lf 1080973874818842696) (lf 15772000427) (lf 15772000427)) (node (lf 1630279) (lf 8265105211006091182126) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 1130522266879852612) (lf 7986798631) (lf 7986798631))) (node (node (lf 11476770955) (lf 3514795) (lf 7969885260326791331908) (lf 11476770955)) (node (lf 26941189365777) (lf 10603446288) (lf 26941189365777) (lf 26941189365777)) (node (lf 112713566560397) (lf 8265105215404137693238) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007368016167116) (lf 7969660047360073564168) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1237015) (lf 117658683621392) (lf 1237015) (lf 1237015)) (node (lf 31339772796967) (lf 7527055295275178770462) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441748167) (lf 9298167937122211463254) (lf 119311441748167) (lf 119311441748167)) (node (lf 9224480056519836713138) (lf 6789068428839538032652) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10773348927599370608674) (lf 878307492130979886) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8389140541) (lf 7084369473998944649260) (lf 8389140541) (lf 8389140541)) (node (lf 1843297) (lf 1130504671472320532) (lf 1843297) (lf 1843297)) (node (lf 9445881521099733975230) (lf 7305703368091958116372) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2483134469) (lf 3424565) (lf 1153055656166457382) (lf 2483134469)) (node (lf 97318390292645) (lf 13691805772) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259987013) (lf 7527091336166825705524) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282160193960349040712) (lf 1130531064315183192) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13758472325) (lf 3211631) (lf 1153049061244076102) (lf 13758472325)) (node (lf 132504104607919) (lf 963865983540641808) (lf 132504104607919) (lf 132504104607919)) (node (lf 16040681671) (lf 7896125303430559924288) (lf 16040681671) (lf 16040681671)) (node (lf 132507192090799) (lf 9002749773083725561864) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 963870386419851410) (lf 878296495940796446) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 105015777091751) (lf 8855256897381701435422) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061472918) (lf 139654889193596) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 65428660084791) (lf 7969822179145682452492) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 10847144912193109418018) (lf 963869287243235380) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12953575599) (lf 9371846803936382615596) (lf 12953575599) (lf 12953575599)) (node (lf 843843) (lf 1130531059885998102) (lf 843843) (lf 843843)) (node (lf 1157563658807279808) (lf 7305658333195195957270) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 1006706695) (lf 3522881) (lf 9002902917461288992816) (lf 1006706695)) (node (lf 26941189349415) (lf 1080987063388209219) (lf 26941189349415) (lf 26941189349415)) (node (lf 13490512009) (lf 9298077846437966217268) (lf 13490512009) (lf 13490512009)) (node (lf 15772246187) (lf 140754334613612) (lf 15772246187) (lf 15772246187))) (node (node (lf 96217938911367) (lf 3342711) (lf 1153055660595642472) (lf 96217938911367)) (node (lf 12282388627) (lf 963875879145439248) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 9372026958916594040896) (lf 1728595) (lf 1728595)) (node (lf 62129856946225) (lf 7305739390291907379208) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1261056277933637652) (lf 10940039198) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 9076653869361651826838) (lf 8265105202209998159902) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778323) (lf 1130537656016338952) (lf 778323) (lf 778323)) (node (lf 1144050110474928310) (lf 1153011674090078222) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 11208532105) (lf 1080963977066709046) (lf 11208532105) (lf 11208532105)) (node (lf 1441187619047702576) (lf 9372026947921477763116) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990819) (lf 1130522264866586662) (lf 1990819) (lf 1990819)) (node (lf 3227913) (lf 1153029266813255702) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208417415) (lf 3391821) (lf 1153029269094957112) (lf 11208417415)) (node (lf 105015240155303) (lf 16912769148) (lf 105015240155303) (lf 105015240155303)) (node (lf 1679563) (lf 7379562420672666271798) (lf 1679563) (lf 1679563)) (node (lf 68726792233005) (lf 6493893499862860808200) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 82814444134824463330082835) (lf 89620801110032) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101716973740197) (lf 1135039055815114768) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443449493) (lf 139651399532616) (lf 16443449493) (lf 16443449493)) (node (lf 17248952557) (lf 1153030365385375752) (lf 17248952557) (lf 17248952557))) (node (node (lf 14966579343) (lf 963864884028997667) (lf 14966579343) (lf 14966579343)) (node (lf 1007677) (lf 7084333445201925619756) (lf 1007677) (lf 1007677)) (node (lf 1826911) (lf 1130500273023090702) (lf 1826911) (lf 1826911)) (node (lf 1153060609606975724) (lf 1153030365788028942) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 15637815433) (lf 1080969474624847936) (lf 15637815433) (lf 15637815433)) (node (lf 1663171) (lf 7379562416274619760686) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 1130537658700693552) (lf 15638241445) (lf 15638241445)) (node (lf 3424537) (lf 8781442902787499622436) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597575) (lf 3457325) (lf 7231952430489609371686) (lf 1597575)) (node (lf 1417261) (lf 1135017070347386952) (lf 1417261) (lf 1417261)) (node (lf 12027736542807803314182) (lf 9371909855430677545006) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257863) (lf 1130537660042870852) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624500363) (lf 3228003) (lf 1153040265016705092) (lf 13624500363)) (node (lf 62125695688721) (lf 810742494416699408) (lf 62125695688721) (lf 62125695688721)) (node (lf 15906480269) (lf 8855446061760190873654) (lf 15906480269) (lf 15906480269)) (node (lf 9298226494919463764140) (lf 6124994647185017716744) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5838725143) (lf 131954482479120) (lf 5838725143) (lf 5838725143)) (node (lf 65424767508503) (lf 95668115193886) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441649815) (lf 9372026971011221946454) (lf 119311441649815) (lf 119311441649815)) (node (lf 1675403390463279156) (lf 7969669056758351577100) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 11611185285) (lf 1008913530592428078) (lf 11611185285) (lf 11611185285)) (node (lf 1564735) (lf 8264961094718503436332) (lf 1564735) (lf 1564735)) (node (lf 193520556818524) (lf 1130531059751780372) (lf 193520556818524) (lf 193520556818524)) (node (lf 141304359002337) (lf 7969822183543728963604) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 4630814725) (lf 3522871) (lf 8560118009296671146032) (lf 4630814725)) (node (lf 130303739125925) (lf 1144026466477916236) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259986953) (lf 9297978767246163886132) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175145191) (lf 1130538760896692312) (lf 16175145191) (lf 16175145191))) (node (node (lf 1171471) (lf 3375473) (lf 1153055658313941062) (lf 1171471)) (node (lf 16174817457) (lf 1135002771930857488) (lf 16174817457) (lf 16174817457)) (node (lf 16040648847) (lf 9298077853035035983936) (lf 16040648847) (lf 16040648847)) (node (lf 140203907735727) (lf 7969741112153366380552) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1543675913) (lf 819744752982736926) (lf 1543675913) (lf 1543675913)) (node (lf 135802102669479) (lf 7896071241543333707806) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288983) (lf 1130485978969063432) (lf 6510288983) (lf 6510288983)) (node (lf 13798700558169410289718) (lf 8707754992490189996044) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 12282355879) (lf 12080144436) (lf 12282355879) (lf 12282355879)) (node (lf 12819292319) (lf 9298077842039919706156) (lf 12819292319) (lf 12819292319)) (node (lf 1925349) (lf 1130538756467507222) (lf 1925349) (lf 1925349)) (node (lf 3219847) (lf 7969786155846221561878) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1543626759) (lf 3227973) (lf 9002983982254581809200) (lf 1543626759)) (node (lf 61026184060943) (lf 15033172035) (lf 61026184060943) (lf 61026184060943)) (node (lf 14564270277) (lf 9298122882434240004148) (lf 14564270277) (lf 14564270277)) (node (lf 62129722712141) (lf 1130538762775740532) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 783713206178758790) (lf 3375485) (lf 1153055660864077932) (lf 783713206178758790)) (node (lf 1482805) (lf 1144019866924613648) (lf 1482805) (lf 1482805)) (node (lf 1728659) (lf 8265060189303468556360) (lf 1728659) (lf 1728659)) (node (lf 1657386792662138928) (lf 1153022668803866632) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 221203) (lf 1134993975838007326) (lf 221203) (lf 221203)) (node (lf 3825655861) (lf 9371909846634584522782) (lf 3825655861) (lf 3825655861)) (node (lf 680011) (lf 1130494775330652172) (lf 680011) (lf 680011)) (node (lf 1007723) (lf 7231916388498450808846) (lf 1007723) (lf 1007723))) (node (node (lf 15637815463) (lf 13087719478) (lf 15637815463) (lf 15637815463)) (node (lf 12953575601) (lf 7896017207143898185774) (lf 12953575601) (lf 12953575601)) (node (lf 7852597349) (lf 1130537658029604902) (lf 7852597349) (lf 7852597349)) (node (lf 3244301) (lf 1153040261929697302) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1122313) (lf 3359063) (lf 9076689898154307928120) (lf 1122313)) (node (lf 131403384971431) (lf 17046683715) (lf 131403384971431) (lf 131403384971431)) (node (lf 1663115) (lf 8855301946572114755638) (lf 1663115) (lf 1663115)) (node (lf 139104127639757) (lf 7969633025762309292040) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14161207443) (lf 107213926793232) (lf 14161207443) (lf 14161207443)) (node (lf 134702322573477) (lf 1144052852273938448) (lf 134702322573477) (lf 134702322573477)) (node (lf 134154915823764) (lf 9298122895628379537484) (lf 134154915823764) (lf 134154915823764)) (node (lf 141303419314353) (lf 1153040260990173192) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 15101075615) (lf 1080958479508570156) (lf 15101075615) (lf 15101075615)) (node (lf 1007679) (lf 95669054717996) (lf 1007679) (lf 1007679)) (node (lf 8523604055) (lf 1130522263255973902) (lf 8523604055) (lf 8523604055)) (node (lf 2089087) (lf 9076861011850404134926) (lf 2089087) (lf 2089087))) (node (node (lf 1044931881714614408) (lf 1135012670153392192) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 11953832472922519257092) (lf 8855301942174068244526) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16443547845) (lf 1130511270958104632) (lf 16443547845) (lf 16443547845)) (node (lf 3473695) (lf 8707691955289546227748) (lf 3473695) (lf 3473695)))))))
set_option maxRecDepth 524288 in
private def p41029 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x86c1c85265806a48e2931c1870c2e0c940dd5261830e18640dd525f8062471a92ec25b0371496e18a85050ea94966437924d0371495e425887123b549561f686150a0e1082929c4db0a7149462d5854c915b22b440c524f84720e42916c8dd245949364458816a497188c3c591e72493173c36852478bba18e2922d23f0c71490e31c9241883e48fe8df88a6a47b05c41c8523b84ba06e291cc3eb0bd6100a91bc7db246b212c438841e883b0fb420e45378ea21b142ec45358a6a158c29b523389b614ca918c70b0bfe1762917c3eb11ba00d4916c85d080548ae1929214915b212c4568634a453185428684208fb3222c3ec43578c5201c4218435586aa0e141ab5227808247ba912c05f012200328d9c185236548560c39214a44704e4009808ca443061c18e81bb239218ea90fc18704b606e4063921d90261f9646987e4a437147c21852198026003c0995217801e04d290ac60d00ca06ea08ac1a3022a0c4a909c15d0eba15ec1d9878521e205aa467c58b084a14ba39ec5bb0e7a227446e88cea423164435e8794a26f0f1489b520f88c217d432446a1827631241ce8b8682770e5c1c98395172504de09d801b026d1a7635085bf0d3948363ad85750156468c33b82312417239440fc8c5103d208642c8820a413182c31c52078c0606b2902c34d068207f2901c4ef0add4806385872ea3ff1c2c19dc5ff0e5d0cd619d8335072147f61de834ea3f703e409a51f98b7a16fc36851f7909622b28fac8db10ce107a0ccc185006e08a40cc51f382260c3a8f8c09501bd47be04a80bca3db1d8c3b087b08eaf447c1c8871305b91d4e3a985c90ead47ae0c581d18c560742247c3b7091d47a647a88498706216442448f1865623c441ec8d91079479e311878b0ea14796272810b09fd478e3a8874f069a14c238bc4dd0e2d47860c682150055471e02e91c6a3bf0c740dd51dd803a17628edc619083f0fb420f51d987da01a421051d780b601a477951d59012232645d88c8a3a70b441c851d18316189c2ec51cf90ae1f4a8e6c06b235d2016043880511ba1f52417c8d3105d472e31b81b92393215c453482b91b620aa8e3c3ed083e021c43388db0fa54716109828691831d6c46051c38bb21d94388856e91c3003440188db0f710f4e1d183d28f8f23843e3888f0b3910061f58400a3830fb420d51bf91b6219a8dec18503311db63ad876ca37701b404651b983fa08140e0808c8ed71d6c3b551b78eb60e6c3b6470d8eca1c328dac23b07211c36386856ea3670ba42f1803b033546c62f084410c7146be109809b01bd46b63958778a35716541e38798a337466c2ce51a98ec616343a58796a34f05741d5811d02d545de1d19176a34b1c9c39085d8a3470e7433b8770a3430e5c2b9919f8af246762cf919b87ae154e44a889710a9123e10982af0519122e2458553091d46662ba866b1181465e1dd8798a32b1f243fe477b8ec21de43bd870b0bf217623dfc2b70e09124e00687bf0f79026604c84930179464e010809902724646293856ea31f167c3c3918da1de22328c5c8910fef23643fb51598b52147c8ac5189878a1e6a8c3c6d90c0e18ea8c2c5e30331456e1fa915aa30713b42b75181869a45728bfc09b04fa037a8acc4530a99001e003800122b145f616c8390a2f70fd422a861f086145e61688350a2eb05bc8ba80dea2ef0e5c1eb5175804204d28b9c8db114d45c607c8138a2df0f9c2d681828f371d8c3cd516d89b615ba8b5d1650c7122d646d88b4a2d3129425585250add459e6c2856ea2cb457c45451638c06014c20a48639116218a8b0c16f0266008406f515f91ba20128aec70b0ea9456e28f84530861203607d83908f8b1f14406427784ee09c41c851598bc218e48a9d1290805221645d8884a28312bc8a947f9a2821fe28abc6a305191f463fc87d122ab22342cf5153895a0a328a8cfc507ca3ee28a7c76303a2189c315879aa29b062c0e8514b81fa04ca8a4c0f90265451e10982ad05194516367914381ba0a328a0c8ed111944fe088810b005544f606e913b84260a3289cc8830b3d44de3b185910d9e1e6289ac18b0c5a07423efc8d30fbd1fd645d87f49163234c45851338ec21dea898c8dd10b9217e45888d310bd21fe476887e903b238c40e4883a1f2223a440c89711051f263e48880a25f0acc1f4512d90c6222c405512b800e00042f084010c7244a642e88dd1151449e3278698917f22fc36e512584260a22891c61d0c9123ae109869303420932461c6230ea122fe47588ed117d1f2e3e588c2a2430d641c58290a23f06340c78390a23b084c127511b8ec21a543be51038742440a88cd10507a9445e88283d28fdb215407687cd8f9a1fb288ac19d0495444e427883591c620d2888c3f707f215ba887c2f7221144363368230a2170b44884c2130721441e0818156a20b43e44275103858a0caa44dc80310af236c40747cf8f9e215a3ddc7bb113616ea413c8c5104d440613688bf104723b441150ff81f200aa87ec4db09fd43ee0d1820091831b743b888c121f3238c47050f782ba0a9c1d283d702da43d642690f391da1fe2878c8f31003225c40050ef91da23aa876c5bb114e236c44d50eb87ae43a647588ed10990f6e1bd823087b30f6c1b783d88b4705742be83a502d516862d1854f0b41439e1b083a107b1) (ReplayFast.packedGroup 6 0x4a6a989c5af2623229c987d1bf23b54916305841f0bc24912986c5e10c714c2e18a81ba821b043408053098bbe18e2983c70b259d4c16968924d08414c0e0908420a603164c1df8178a5ff011c97ec5f50829487612d921ca5f7047c21152f9808e01c404652f7807a48e297ac31b25294bce37486488c7b1874950463b85ae04022d7c63d0b5e18ea978c07123954bbe2ca8178a5db11ec0505121877a4482975c38b06b14ba695f85e1007a22a48989280a5cf43cc0b552c380c24b0a96bc60d03714afe2f08636a52f18942185295a3b64a2e9269260a4eb17c4324522180c6488292cd20d23b548c62ef863ca45317ec20a522384ca4876064921d037148868ed8619243f096c906c871103206e28f1c62d0861472e30f8430a36b17e48da51938032464a063c0e3018d14de3118536a35b18ac8f151a380c2487a8ccc073244546163069220a2eb1d6c8cc51618c1a472a294c5dd0a51453e30692d6a21b184492c510380d24a5a476c39d241923ae039916091c701cc8ba48dd8316453a46dc7670add23661ce910c91ab0fcc97348c588764afa45dc6d7252922be02d925c914b0fcc91848a380d24a2a450c3ed2451227e0349274912f06148c248958eb6468a445c7612359059e0ae816682db05740b647738eb61dca0cbc185032d06560c28194833706140cd43fd87d60ff21ffc3eb07fd10161f5840491130d74881416b82ba05aa0b4c15d02d106f60c381bc836b061c0da442187da10820dcc187037106de0c381b68f071d743c147898eba1e223c2c75d0f091e063ae878090b30ab4475476f8eb61dba211c3ed08451dc63ad87708f0f1d743c3483f90b220fa3f7c8590fdd21ee44b88949097225c43d47db90961f6a3e0c88b0f8121be445886e90f3231443c4875918a21d23f5c8c50fd503de46c80f690e72364439483791b220da418c8e310611fc647187f08f73238c3dc487791c621da326c8ed0c9915864768560907323b441c488791762352167c8dd059d003646d800c8c9b22bc32645bb914a16ea423c8a30b75211645085ba9087227c2dd4561910e1582418c8890ac10e0e42383828fe721141c147f190860e0a167c831059d03de3f980f68f731fc407b400d8f7200323e0c7c1001949fe031927ea4c301a4930527b887a49ea903c189240d1c5e3b28716833317a40cc52118ec648428edc06923b5465e3b19196a2b701e48ad517f80ea45fa10ec18d04391e563b187948f2f1d8c3cb47998ec61e620d6c189035919663b386588ef31d843bc47778ec21dda218c3f508610b760c782dc8efb1d843be441587e6105290dc591243522de31488b6a3530f048d451ab8ec646aa89ac07b2269458e1f99162a5cf127420a52e587160e1c1a8441b8c160fb4922841aa5c7136c297522d888248b28e4c34122b906ee3068187239206ea970c6d90c690d5e22d83f50a3a0d5a8b9c1650305203e305880f22e64822943c5fb250d442e1de910a9033212c40c48678786060a407c18707da203c43381bb24da1082198c33107214b7e1f28182a5bb011c96dc06b01194b3e31192cea397061c12e86d9239548d63059234a5b3188c32785d8a45b00f491691b0a5af477c8e4d1c90c714b562b4853888070fac2f08402a58b0fb496252d3830e09940dc522d91520fac2f0922ca4d30fac2f09268a5a3061c0dd529b830e183494d5259830e49fc1329258a59f1e2c3a752cd81c2021a0e8c07703160d340e852cb8c16107a964c003010d4b1e06a802aa58b1424210523b830e48ea961c60d24b94b060738086a57f177c90452bd8c16490295dc6510add4ae61208390a2a70fac01a9152a56f1dd434b51f78fb647dc31b521b8d9e4622294c6db0c6d148e294852291a720642dd884b1149234603c921a89d713ac2b744bd897a15ba45bc3f500f214b4218489d8d5e16ec45b88dd113922e632586af1172234c468873ea31f15ec8c752b5876a0d4a959c5eb0e3d4ac606487e191b61f82957c8d311714a5611385e7090a4a52415c82b05514ab6219808ca5571abc45ec819109622f2465d1df0e12206438f884b11954aa60b78134a54f011c04652a58b224442420c8ed10820e0a227c61f089d4a8e13a8390a4bb061c92e52a18e161d3a94fc3e5226d4a5e28492968dc717c432786e30d354a5e1f68619253e49d618d9260a4af010c0465225a43a03223f1c73f24ea20623e1c069252d1ef6034925723bd031e30c8069030e0fb4048825b244a1f0c3e087bd1096222c46e8871102e1f8c21081bd0246031a94fd24d084121ae06487e510d549c62b485650a5d217642e88dd00d249c2415c82b101d4a76020808ca5370c6c0dd52998ad214ba943c3f3009a4a1a94bd255249a477e0c391dea52b192c33c52938e261d42948c5050ea5486e30f83f508b2486a947c3f5009a00ac946c4df0add4a2e1f6832524524984926d24d10dd4a2630a841ea50f128420a444f8bea113a291c5230add4a160b78136a507162c2b75257a4ae2062940c3eb080549fe308841ea46b48d440c527d80ba107a93dc05d24a949e63878390a4ef16443cd434b868a0d2c1c852759096235a939c8dd113a16ea8dad1b50d35231e39f88c7119b236c466527190d2476a937c18700b6477e30b91de889f113c324526d8a0a0c5409c526b87d649a601a8402a4cf)) (q (ReplayFast.packedGroup 6 0x13d486e8faf03e20bb480893698076066a8ccc11921a6031c46890b908de4594818802d80d201b494d9065011a00b4022804120223d1411191bd1006215c8df9261062a46649aac50508454d16032831b25a1046694d906522ca40c4063860d26aa42e422d811926d218d4453885725864d147bf8065097e3f8c86c851f04ba06dc18a9198a6d3031c2f093678bbe4d7e85184f321b94d1630692c303723dfc12e9344a6ab4594818860d25364194063806926aa428c279846521ba177c953936700d6215c7bf88a70c6a1b4c87085a709aa12747a293578122038c90e5355a2ca40c4921c0690c1a178421b9242a2cb031c23580c703ae40448b282eb05d243749a9c4f71f5d4ab627a8faea2cb0794869916500de02328b2c047008a428c80885e12536419401f9165033642e48af8119115218d43039360a2cb00fc21b819b22ca4822936d35f1151487e01e9354a347457c454863695af136c941452b90ca1f140cd40c7a18a4a6c832852b2172468c80880c7005a011c02090a31e8a10d41118a8e818f031c03692ad218a031c29590b92346487c869901100da2b5c2f7935295af487c869901126ae49b485180f9007e3ebc94088650f8a066c1748ad6a6cb01a430c923aa6b34c3c401526d80da4d64408886903ca40c4034861924c249b4210535980da44c49a19353a6a6428a9abc06d26a7119c046521fa022182c21d85e3243e4d4c84786391152229c898915f237e46cc7d7934321464d5c17584f921b94d5e0cd8001083d487e94d9065005a011c02090a31e8a088c90f53538876182c036929b20ca02340f0903100d24d4c23190a2a6a700fc2f1921f2502216c8988857115206e414c8636a34714ac85c80c7218a07c486991a303ae40c28d1c045087601b403491a31f5e03e4046880f08c6178485151a3808a182c036922d2146118c0464a9383c6423a295c0c700da431494d9065152600b402380450082428c8088f450446468c90f90d3239614942958e55269b12942b7521f88822a3a8d1c433151d2a4e9ae80c682331b649b040c7823242e403880c71e8a01049ad41199fc604647bf805f018e3d1486285091526468c81881e521a6075c305843b202210842f19352a347142402f80412536419412d86192346434c90f8509084210d4906d0a30bea23528d1c619087648342104a939fc614247bf805f25364194219846d21a6182c210887110322a4c92e903095272a4c7f141199fc6431408c9011234610cc9a6903103ca434c2f184572172019c284860b08424d4e91f9208a69b10cc032811920224a6c832935703f2434c2f1916125e712d486c51a3818e3d14896c06b25392a9e30d92f2823307b49ab40c79fc643140638f7f02322a9a570c04501192a9e035934c951f17bc8de912d2501046686284331fc64a6c8328a932062052484781ed03f2404486980370446225c9a98802818f3f8c862929b20ca02440718a8f018e059408c9031152707849ab4119a53641948d186190c1a42e422e90d2818f2a3c219929b20ca038c7f190c508ae42e429a850902922a4c8478119154e031c0f09030954f00dc0f69010951f4a6c83280e3017e028c7f190c5154e4d647f18a8f0a822bba547cae1023e2a3a553d0c526ca2b9494d9065154e4c9a56bc1f9211d2a9e1c383c30772093c2a08aa715ae0a5455b53659fc643149acc53500e24d36046804302863eba8f4d1e90f054a6e94d934ca69318348b5529ba5364d647d781f703e607a4869908f202218348d9916526914b7610f8243112e404294dd2dd1efe01849ac8faf26ca07cc8479369214600f40f490110bde0ba40cd880310ae07dc869860d253610dc0dc8fe3217209948ad862521b14da69b481e920214da69ac8faf08664d940f9908f09e6437417692dd1efe018401d85ed0336200c42b936703ee434a9b3d2a7253601b47f15365a5ba3dfc03093591f5e43140fb90d30876183485c81f303d2423c80891b31006215c0dc826526c312b486c5359a6c242e40389359218a116c92b5361a5ba3dfc0319359218a0774818936124ae07cc03681f703d2423c7f190d32022178c9b1843709ea428a9b1c31b03754d869ac90c508ca428c23790d325ba3dfc031843324894d6602192dd1efe4d647f1806d01f24d7485c8063011a10cc0fb81dd03d2434c81890110bc6203a9afd15f03354d76036935b88ae02329acc1f326af0524847535590ba4a0296ec1f721a64b748519355086e4d3a9aac1e9202207dc86981f3211e0774818935500863ebc8d98803261e4d3a96ec1f721a64d5c0ee903125ba10cc22890b926224d229abc60d26994d56035808d03ee077486990310c1a4d244539353a61e115c85c53518b4e43829a7c4af21714d360ee9030a697127426a534983d24d1e80885e30c714d1625f90d8a68700fc94053418c3201a499fc25d24b10a16142933d8c4e453299dc02b024a037a962c067258946063159180a673090499bc65326454cd61da83e8a6671674418888e90d7018c93f825f10d54cc6168830aa65f0584189532d85b21c5a995c21b0bb1033629f8aee819744a42d74005819a0014065532984be1aba993c59302f14c9632a9323812e0872319d1290c654c862cb8182a63f14fc68d531d877e060a98dc3c107214c6642883d8a62f17ec34b531580ca) (q (ReplayFast.packedGroup 6 0x20be3ec88ab000a434c86c88af0db220bc83248af8a32436400290d30c0e18dc95f9366905f0b3c808802d1e0a016428c80551e8a43643f08f7f239e074c81847e18fa646fc28c90d9000a434c30384af083e42e2167c02d1e0a016428c90d9000a434c30382cf217248dc00290d321b214642f18607005a3c1402a8f4500b20b3c85c87e10c6e438436c90650da600bc043814701c243147bf85a907ce45bc3da817502ee1e6a3f0c3ed030a016401788a9114e22ac8af91bf0fb2225c21080870236029424947d7a3ee021a167c02d1e0a01547a282cf000a434c2f1802d1e0a016428c80551e8a00bc86c8607010e1f543e987d922be1f84455889726be18dc10f90650da643842578f7f0122032412a83e7058114663eb85191fc51f76255856e8faf01547a2800521a600b4782843f2172111c86287d721b2456c31684af20623dfc02d8265012248942da4519800a434c0168f05088e431422290a3027e4ab228bc5190a2e15ba3ebc02d1e0a0b3e07092b080ab0014869802d1e0a0b3c21f8447088a42e486290a3097a16f427a915b00a91ace3ec88ab0c710b3e16790b9005a3c143598fe302c23ebc0a690c508a6147c9a846b3805a3c1409f93688d63423c0f390648d4f075484745b584ca4b5a25ec44b05cd0b3e0168f0500ba436400290d30c0e0b3c7bf910d24fe40c443788ab097a471c072906503a64d1a25ec00521a600b47828033006a00c480890a31f5e180c173845f09f2431446290dc859f00b47828e55059e428c25e8161218a05347d744bd89ce0f3625484b30add0b3e0b08faf000a434c2f0802d1e0a017486c8607027e3f8c920816f0c6e1b6483280c7a2de4382002c02d1e0a488c83282cf01ce3d1400284af2172031c86c861100ba0f3499f9030879b00b47828319214612bc85c80c700ba076480883cd23ea200a1e6c5ef02c23ebc9b68a92863317d423082e6859f00b478282cf21720c64063843d0872431485184f502c50c6686c82cf2172488c8328319268240c218cd0d9059e42e4308802d1e0a07648088033238d0b9e02688d485c300d48e342cf895e0012155c4b9097908ce309923a800b488c83290d9005a3c147bf8005211e0aac42b823303c640c2155c005211e0aac0168f0524464194072805721b21f4c3ee8087059e3d1404882e11f5e4a6c85c861103c6487481842e1859e3d14219802d1e0a395417090a30872110c85c90c50b52153428c84a509d50b8615585f500a207bc20a90110906088c05642cf818e42e494d9368855700b4782803303de4042002c02d1e0a001401a803121463ebc27a8118800b48347a2802d1e0a488c83280e521b2097c02b934f0faa1f4c8af8857237e22d411990310c420aac85c8455000a16d436981d92022002400590dc8557031c93f42338c2622ba005c2eb26f500262f98648800b488c83290d91ca6394412f802d1e0a03949068057269e1f543e988b50fae20bc3f080050192002c00480930466023c42b915f1e8a39542c183b30d4e1e1492e88ef2062062c03d81d9202212ac252928f214617bc0cd82e705c21fc2119d15f05520aac2da8395079a160c3c288ef11e620743f8880104660b840b5819b063216c416745b58d6216d4359520d805a3c14911906501ca436412f8057005e0244906934f805a3c140438151028a052c8628fe31f5e234427a90b90872428a911d0d9005a3c149b8936f1e8a07d40ef908f2062184c9bf934f1efe02440709222a69f4d3c0168f05087a10e49b0537fa1b2077c818861303ea423c0f59011005a3c149b78f45005e4dc438091cf1efe12bc85c91f510b605440a590c51f5e11a42d484f509aa428c241937d8bde10028e7c613005e03848e7537b8bda066a9bcc439083d4dde23c8658a6eb0b441a95373a56242e29b8c02d1e0a016c0ef9030a6df07d49b7908e818f00b478280c708720134851536f805a3c149b5c14b26d305847d753618296428c95690c4a39f099404391cf0371015602a8fe2a5e7053486252b1895e3dfa94dc02d1e0a04fc0a68fe311a24312906d2b10fa504660a890c4818f00b478284330872483202ac13f1f5d00b6063802d00aa42e4038845b2539015608c908f00aa182c94d40558232423c02a929b83f2434a02ac02d0082031c08c908f25364194979801900de01ac8188f7f258620448af81ed2022015421b90a3093a02f427a821f1f5e00ec44b4055818e4a6c83292f300de40c40358f7f258611ac40b886f00aa10842829351a6a21532979c02d0082023423580c6805b046484781e120624a6c832802d1fc601940fc90d30c1a07b48088f45006e088c44b880310ae49747bf81b904ba4bca016cf450232423c94d906503da07e40f0901121a640c42f1860d26be200c42b92c31efe031c235802d269d4d5e28291998b521532319c6330801459603093568233459481881190c32184c9b090b8823304648cc535f806e088c8de4119818e046480885ed0bde4d7a08cc11903e2434a8ccc11921a6459481891991fc64d14408915f26d207c48085369818e4dac85184f309ea43747d782ed26d14dae9b780c6a3330464869929b20ca459481880c711a242e403491991efe4974408915f26d6428c0f8901126df4db401f8faf03360bac27b90dca6db00f4174819aa6d7046486980c709e6) (ReplayFast.packedGroup 6 0x21ae04880e310d54f6e02e8420a7b3193c8e853d78312062c0fe53d58bf64f3a9e9c6090c714f462fd845f279f126c20a53cd8b8e1a7a9e5c5f10de611a432453c9902e21bc21153c78daa18d29e2c047008613f2056c09101c602b23ebc05d0db6177421f860b0fad1bae30d86ea916722cc4318400905b457c41653c38ae64e7e2be939ea783016c11952aba55606e29dfc3f5098147d621991f4a77b0e941ea53bb823e05a29dcc5fb0bf213ea88cc57322321dc29dbc3a1064e0f549dac83d10a14ece0c6818b050d4ec6093812d00554ebe26d854909f90c26184828ea75b086414653ab8e461ca42ec53a98af215ec66553a78ff216829d2c5a101da1fbe3f78898a74702dc0b153a18ad21594299539f82da08d63fc859c845f08d41b9822ea72b0ad49ca539da1de43cc1d9936f02da1a8c9cdc0bf09814b562c592d50981484e26d858b084a152446785310e62045c909539987720f1c3da539788ee128a9cac1bf05154e4e0e28354a72343b431b538f872a0a549c7428f8c0206b2145c28f070e0a2a44ac5710f8e22529c7c20904614e36101938303f54e2e0df8354a7131e8c9c0c6bf27014e1e0df9385a5ca0a229c1c5f703594e061e28798a1d343a43c2537f851a076c148537b9046099a9b9c209052e23b29b8c4e302014dbe1d985830f0d4dae2c69196a6d341043ba9044a6cf11fc0505361814608aa924c5c924914d4e2ba8770a2af02fc8ab5351a68e09b29a7c591232d4d2e3f8883b064d4d1e4008828a67f153c3b85305837e0a22979c6010bfa1df2978c6770aea1dca96ec57511294b360e0802aa5631a8c3c352ad839647f294dc7c1108d4a3e343867d0bb1497e1d3878491032204289523b8d521e1a91bd1170edd4896398811706a9488e0e2834ea41f44143b8484b9096121a906c83d0ff947de8778786a39f0b5c8e3c4df0201468e3d390d2a2df067487f910d8eea093287fc19d0619438626d8530a1bb01d401550d98d5222fa869c68b2265431603c9148917f22fc3c350b987661e14878816ca1471cec68d508f8be21a5c832c5c70c9140c61889011871609327f1c38704993ede2ac848c89d313a42b74faf8e761e12440c88111e5212e42588e69eff239443c848c9e8b092c782c2170d2d3a9602892289d3f17e439785cf0d2d395608b873106a5394e0df82869ca302ac0628297152705b4477c0ed115f1fac3ff485d877a0cc414847f38fe6217403480671d3d21763f98ebd00ca3a923f9c05900b601747db46b18bde4d7a22ec45d25e100b603990fe800b001425a802c89db18640dc444d81f60b72142c07505090b8613688270fe5046628283152609015e301845f05cd015630691b0805b04640168f051efe015c27690a3006a113404387d3237e01548188005095a0b82226cf7f005a3c14070844c823313b48518005005a3c1421c81188d4f210432ac81b046113b6276844d9e8a058422644ed9efe00b478280e1005e113402a903109ea431432a90b90c3210f48e3444d805a3c147d784ed1f5e00b478292f3115e434c4779065005a3c14018805520623dfc02b8005089a03847a283e30b521bbc35390a3088a178435884532172476c434887122be206496e92d704aa0b02358c00509aa12b424190b910ba1002353c45f269511360168f05027e3dfc45790d3005a3c14018805700aa40c435380870c1a497c85c80050faa44c47f180790a3e4a5c22686b091df0154818802d1e0a00c47bf8057000a039496188170fb2021c09f814d087e3f8c86290b90c4a456a457c02d1e0a00c402a90311efe015c002861b253642e430c81f520ca039492e88170fb2021c21c90a30dd71bac90742e1a3b642e202ac2e121a62a4c0168f0500aa4194457901100660b848698f7f00ae03949a787d522be002c86e815102964d4c86248d58bde4d0a457c2e103b2434a417c3910d671c3c16e46a7805a3c1421f86a685c30b84353c65521710b860168f0500aa41947bf80e5087e182c35390c505c21acc85142e18c1600b4782843f00aa41947bf80e505c11a9e0168f05087e182c7bf805700aa419407292370d4d1ace0168f0509ea497c7d746a7805a3c14043803302a21a9c8084655895a001228cc5e326bd0b3e10e8390818f195410e405580aa077c8694055800a3dfc0168f0500aa031c21f8119895a42e2063c02d1e0a1f747a281db26d6423a02ac05503a6404202ac02d1e0a00cc3ea915f03b6423c00590dd23663ebc27b8118800b00143598f7e800b001486990d90a32031c80890e100aa3d143f082cf20c91f862f186070db2468c9af42cf859e3f8c0b7916e8d67001486980c72022178c28c80551e8a4364303802d1e0a1acc3eec02f00ae4b32358c403214513b60a5908e818f031c3e991bf0a32436435887dd09da3dfc93f90b88fbb1f8406346b1818e00b4782805d0fb9031e0168f05018e015c02e9372818f0b3c7f18519005a3c1402a8f45005e021c07080e71efe41940b780c6859f14640168f0500aa3d140178059059e40444178087028a039c358482f8fa646fc16790110a32436400290d30c0e20bc86292c50fbb42e4276c7dd2146112c27647dd8faa44c428c802d1e0a01547a2802f000a100c86944ed800a434c86c87d9115614643039163092218e400290d31caa177c86e84ed0fb9)))) (q (q (ReplayFast.packedGroup 6 0x53c683390490cda53b2a77c97912fa1762295cffd20a24df401f852aa9db0d845cf54eb86c2327aa74c66d1775539e52a8d0329022f2aa72c45f0945538e1e280dd228d5386089816304920c4a32cc47d0cb1537e169802aa9bb442488f82d50bb11c46133832102cd11e688f91110bb20b54388839108f215baa6dc0a302c553663fb8158a92f1d24a4b54d7843200aaa6ac1c101ae0a2aa69c7cd10a90ff66968c6509960ff223dc2d1299d11e623c847b0439464e05e91ef232605e2a68c2190521533e1e287630e921d0c995d11f26560e42a66c2c307160ca40d78290a9970a6c1508b7aa97f0e8ca5f54c9817e4bbc1458117035e0cb2a63c2a1290153160ce81fea9871c643b654c185a604248e354bf87422fb2a5ec113062144ee1e2913aa9770b541c854b9818a05b2a5bcc23018a2d8aa5ac5c10b7a1d52a59d3eb234d52c688891e0a95b008409c545f80d64bba515c59503050ff6667835b072e0ff432d87b714561a7452a83d9109e43e43b6871906ce101c08993af0a02060c26e943128be46aa515c65b072e0d6c88783d9109e43e43b687710e32153c2ba8367033a0d6c1ec884d21e651e45148a2b191e469c0898b4f062250c48d582d50c46193c3aa85d90bf64eba887c39706b61d8c149829b054e30841b383c5193e443c1d083d5109e43e43b885752959443e109910f049552b605d8d0287fb0e5c1ad87b707fa29541ec884f21f244dc1609067295a4d4c33694af89862eeaa56ca55179652042618d02a94f026c10e4a55854e0a845e543fd872e0d6c21994a707b2213442790f3107243e489b8367033a0ff452a84c329570e5c9a98763145228ac6478c0f0742520c5a78595078e50c48d586230e62044c0b194ab249d29561cb8c21193e0e8ca418b610b2a50c48d5862314aa51e46814a558e62327c52c8a550aea1dbc38c811302c60c44a55c0af016a0b0c16a82d306561d540158117085222962a490e087fb067410f942b20ce094c1268ffd030605840c682170bd250c48d58311032e188c38c88a510161dbc82888630aea0ff2a54c24d05ee0e42a53c29305360a9c610819d28b552962ca83c70f35528e0898162a94302ec0b1830304a5527e0b08310a93b1b2c2ec549ba356060aa4cc29b22ed525e3a185d8a92b50b40c15493a26e0b02a48c4dd09f5519e33b9466a91f50c40c1548d842e4ddaa45c7cf07a952262c0816ca90f1a8c36e54858176093aa41c0c5284d52061cb92dd11da23a41bd87cf07ad51fe1df8390a8fb0aec0ce942b061551ee091858102d540c60ce82bb206151e608994778176058a9a9c66b26a551d60d28204a8e7086472954718d6e0a22a37c113062551b60d285d8a8d719b483354698ece194c1c85467815608c2a32c19105860c3235cc16106151ad635a86b90bb1518e0ce8204a8c30ac40d5945b8426093235bc6b70d761762728c3af1ca1463e3ae918e865f10dc19753ed8c1a4fb288cc3972231491621b9244a4770ec491d54438562510aa05c5df27a54f862f6940aa7770a6c9f052a98b024eea92ec073255116d602d85b4951f00fc547475f80c2497207bc15f01ed19363af864c8f73057c3dc544f855a516aa24c583289d3ebe1d68faea6fb00fc9be54018c465002276c06909d949962219264a83301b48fd52f1873a4bc28c0c5212301228603388a0a22f445c8db52ff8b2651228f1c5fd283103ee18080fa88cf119c97f407b80f6478a903c053240d4b661dd919725b21e5aa2fc6230ea951761d990f321de160ca27816b0e62045c299545b878a1b2ca2cc1c32249515e2b8859ea8ab458c943824aa8a716b426a54518222058aa27c3b30f0951360df91fc9f5f15fc7d7544b872a0a841e85449878603740bc54478af61672a22c2d321b9510e0e186bb224951063db9136a60304bc980543fa1de1e1c3c1855d06462102a1ec16d115e03baa1dc581023e05aaa1cc53f0b4150de2be875d0b3e463c44686a321e6123c05f816ca86b1674a19d18d0f09394e1de8e52a86316541e38796a85f154c2cf542d8d7a46aaa15c38b2853067412650dd85120a3404a90dca02340441865427823a059aa12c07523d5508e34a9132a8431f440b6541f861604248f052ef878e4bbaa0ec38107420f44a0dc31704cd506602582490359125624a856e865f17848a99208865b0cbc1bc832c81f703ec35952d780b64b5a46ad13111a9505e23b8ad6a82b01b48b85413823e048459c54118a3a1d4aa07c775281b169c3d6540b85de066aa04c1e7061d501e24d8696827b01cc09e540586a644d292cc06924b1500e01f85ef2379477600f91dca7ab11849ea52598c3249629b6c5ef26d9490692093088803178420054018c9e1e2c37286d0a7ff112c9ea53fd88964fea89cd1390ee14fee24d9162a7f30c949fbc50b19351bd637a85f10d354fd62199280a7e7226c8de537980ba216c8df9378900b17bc01f880523794fc602d8086a7df160c0b653ed8bba18da9f5d0f507a94fa640f8852905b1464154c82d055120ae36b825d105608ca9f3c43d22054f9630c8422a79f17ec0238463279d4f8e3608288a173160c85c4abb95764f84551829915b14f8614a829d15512aee54e8abb05462aca832c5f120ca1a6a90ec06124390c260278308a7bf12d414353dd8b9e1a7a8b0c06922c1) (q (ReplayFast.packedGroup 6 0x5736351934eab972fb460b8c27163657262c083b31f5e048ca9f55c7993e2cd465295c5875e40c2ae1c473091947a61d4831d04c247a2ae0c2170cb156fe03b9326ab7b06a4087830aab7703d466755b9a1123f7c0a28efeab6f1a8c3cc55b581ea0ae46675455816a5152ad9c085196156c60368138ab5f010412555a980e646baad2c213050e449405f86a319be4fbaad1c1ab2021549e0098138a9d70734144545582c202bca6f830aa67b0c2c911c16122293cc67988ecb01c23d828dcc4330c71443e10281fd21e301bc8f5508f80de4cf2818c6a92a66337e878936e881304ac91140f5879634ac07a8213072e10241d38cdf06b60f5442790f9033a0ab412695a90cb6569266fc409074e03d41cb903119be23a43e783d7054e349266fc1132a4d102607a821320620b7c2048cdf06b60674156824d2b52515432d95a3054e443c6944cdf85be102407a821320620674156824d222a02ec05a908f23711ae632d86e081eb0e5c818950901ea0e9c1eb884f10a643e43f58d2526a61ae466f808519db564407846b9a6a6130c68242398afe48ea07ac19d01ea0b441b3951481eb40c4a848397297e03d4a7583d7109e43e49a994792a0103d6a5f90312a120e5c1e8884f033a0b7c204875b043e08e43db8dfb1ffa51e408994a31f3602d401d819510121fd408380f50fe2081cad19229049908e6a5f90312a120e5c1e8884f21f20b7c20486b903e633b4818839707a2213c87c87b710a61fac42695b11ab634b40c195af0472528aad8cc9f26a651e464746b9a97e40c4a84839707a2213c87c82df08121ae4676c08519da4d4c66fd47919bd1ae681894bf2a120e5c1e881830f6e384442987eb109a328469695af07161ae4a5155af907250c41e3873107220b0c195811725de02fc07755ad810a3b4aad5c7b7209156a6a3b80bb0606092aad3c2b10426450aa30c68728c156963b885751a09568e126865b072e0f6442790f90eda044c38c85010a06136c2a65031a0620ac410995a18306450e1e19142ab3f02d4125559d825e0d4aac9c11d065540c68188d2aab23028ca515031ab261dfc3d883a7057606741cb86d3043e0b7cacb94f120620f542198647109a43bcac88ffd20c6178c0cb915f115218dc30486070f05566e88a959987160c2aac9d5932b2f0d9c0ce959585a25452ac9c2df081240c681895918536308a818d4bf29e20e5c1ea884f21f2214c3f594790226528c05190310aea337cac7c08501e140c63b8876f0cb61c64818558d80d64c9aac5c58b07821d2cabd5589878254aa9c8c583234d1ce639a87392721561e1d0836107a947568ea871eab0b16541e388dcab0730945b294831945560616980f9061555fe1cb876eaafb1d2c3cd557b8d7a1e6aaadc2b5038618fcaad828aaaf3207c3ff55778522074c14655758d524d42ab9c55d0f0955c60d78354aadf21341ec556d984654cc5b151438d82450aab5cf3301c23d92ab4c6a90db95496a928782aacf0dcc1e85519aa3208aa3c4c7310d461e22ab2c19d0576094a8c4c6cb2311558e3378d06aa774e3c1ca881d2a7555861eb83951799557e18583910322081c115555d8efa55649d5555ba44e080aaacc21b0cb107262c886c903921e6c30e8200aaaf512c9f4d3e9271d555687980c50e22156c0b65553a2221deaaa8c1a30615553e0c8830caa9b0f1436582890c565292a82c7312435237646e95052949552e3ba8312aa571af4a9555498f3a44daaa3c79d1a5555163449132aa874d4c682548b809a13f247ad48b11e951161c2838b28895506a24953fa1e205aa72ad4491caa05aaa9ec569094554ee42783d6aa73063ca6f5527855a549a8abd36f22ae4fbaa71c6cf29c554de1c2830aaa6b1d9c10b83908e23057487988230e222102a99c583297150fea1f8268a9a7534c0775527833a549aa98cb6111b22c2a9b0c75b103a1fc41619360aa5f19b4104822caa1b5434610552da6a6303aa95c5910f314d86185819126c2058aa85c0d92a1554a60ce865b0e324042a93c30b062650ac38c865b0ed954961c082630651548e1d7816ca58f036c963552185a64422a7ac0d729e9547e3a58352aa3b1024667551b821e4e8aa8cc1910615522606283af291120fe41f88e8aa2f02fc977551582260c2aa89c407275d1ae611e86b8aa23094437c824a90bf217c33c54fd8212043c01554f186c23282a55d0f502cd526e1c582888813132c2044793a1ea0f5a295c71923e510261fe8c651a5a53f43db949b0f6e54241cb852b297e0f5c42790f91a4a4d4c3c982c1081253c23c9cd252a121e4c69284c3072e5424a5f83d7109e43e49a9884d107243cca8094aa8f270e5ca5f83d7109e43e49a987932091523e327824c8f27130ca80479187160bf4125452ba91e1e443c987b72a121d8c3a18d252a220b0429588e90f9e45dc5bd94810cda1024833452baa120e5c9a994f3081310cc34e91270bb617f4204852aaa230b44311911f0722085c87f91112a1f1cb42ec550d818a2d82a47c7b7291d542e069802a91bb074446e807525dd542614d82a71841541e0d79178aa0b0a1446e807702f1540e1038390aa030d8464754ff8b221e5aa7ed4411a5953ee1c5932aa9f307040448200a9ef0e2c18654f581a200aa9dfc3f7277d325e64b811f166953ce833866d1799) (ReplayFast.packedGroup 6 0xc3459a8191287e206ca9752b582f659047b68c232c0e03d4b298209052e0e743ad815d2bbe0fa495a95750ff620743f894652a5d55d6062964302ce0b4408b830d03a6575a95ac15d04120a5c1ce8d292aea54ca7b6cd2b02f659047b683bb07d20a4cb0e839d184656dc5b0866d2569595640e9613ab2254c295ad5cd256a2d82adbc209073a0eec1f482930e320314adb88df2c260eec1f4829304120ebc0ae839d28d255d63fd811326c151a61d794832912327c8d48d129edb59040bd80f52ca63db458d8b6516c22d9c14b839d0cda1aa495ad4c311ca1f2c36e4f6d81ea05ecb2096530e324ad414b82092c0e0314b2a8f6d1a5e349c9bdd5752a653db6062960701ea594c10482970e323db4168937b0ff61ffc87c882704ce06bc1a8873128d242e46945469873a1c64b09537b873a031410482972a6605b40b38d290a9e045c33695d70ee606bc9bd88de9edb594c1ce875b018a581c104829702ba590cae387fb0ffe0474a0d87f1104e0b0c13383231eda17e4a3486989edb0a5c104960704da1a8c38c92f11faa23ac7a78f6f1eda04dc336858b0a5a57ac6815655818a05ecb038209052e0ed4b2187ff104e09b4aef8d2f0d52349aaefc17b2c0e0ed4b2180c504120a5c0ae875b073a571c08e941b07be577a95acc25184e30841ce8583076619b43b688df21e643bc9c8816b28922fb408b87312569594eb088b7a870720041c15649ac925872b28c0ab0cee08bab27c2d123e559363fe964b8fee054ab24c2971845591e2a78772ac8b07f4102806f2299590ea99948319495906ac882bf184605ecb0683e9076a34ac07a8bcd073a2d8c07a9607179a082414b80c52c321f9c07648e1915e03a207bc0f711c158fe14d829717511a26344877cac7b1d84a0b563b8f52222ab1cc1af06a150fe1d88823287d47a61d7815d07761d6c1ce82092b6e465c40d86a32a5e09b40c8882523d20c32b1bc3a707ad4a6e0d981b1253558d60398132ac670afcb065525875243bc41c9525108158c6104822aaa9f0b0caa7822aac5f08e4a0b8bc0ac5b1cc43c1562b8b1e05e2b14c3a91081589e2c887990d861b24a7756258eba1d6c6975623a20a0f5aacec2d12b39557e6968d2507621aa413654678586557a470c8e103354bc61ce92f12416519ab10c58f025e05e2b0fc6290ea1587607a8bccac171d74b05561b87520ec465255b7875e43cc411816d04da15dcadb5619a1e65554a998ca4a56b0b4495a5617877654aab0ac62b0ea1584e336876cac232f4458595c51795583e14f829717954046af49533035e4042a81c2d12bd254cc0d787ff104e540ab06c3bb0f4a0fa2b05d53328371fec3ff87f1104e506ab03c3af07622d9a515c3bb145552f62b6809d08fa0b3a808d34704cd28ae3d2952a81eb03d43b090112c0e1de43be86910d161a04a5e87b5078a513c51594dca97b03d4b03877d0d021a2c3488779033a40443b0960b06ce1ed4b0685952b0a4e64888911f297a16540ce82d505a60be42ec81632bba02d4057824703fe517c015560da022060ab05c0f52c0e5826a70877cac0f1cac07a56058fd603c2515ca2b2221580ea2f82012bbb186caee560187f20fcc280539b90ee1fac24680ed08e64e6aaffc213055a0932af7c6c32bdd57f63188200abf702fc07654b182e604ac09294b0abf301ac0378286abef1d84a1891ab0b2a188caa9533d81c23b12911c72b0ef9404607a82b906d64cf41f4819d20221dd4a7b92230625404607a82b906d606743959010a67b06741b582b9070a0e1c99e4fe38f521a2c7f183e8a5731d843bc9133060e0bec95c8162abeb0bdc11f41a98352567aaf9c7a1111557c62c887990f2e1b0ca4b55ef8d924eaaaf6d5350da157a62c183b305a20d44aeb95418e62045caa055d988aa1302a6cc0af01412296a6c87fc81eb03d466788a507ba2294aec8387070a57a232cd28f0cb21762af4c19d267957661ef88a4ab771b3c148553f8766160ca9f936e914b2294add545581ba0a42452c36b2bb2062c45282af0426067488a81c114c25152aecc36b2bd156961d995a4abaf0b441a748a581ea2294667545f80da517a452c36b114956fe8d78390ab6b050c74e5595ab2a37f211fc23f072156566ad80e51b155636ab58ed2a83f43bc7d748a5ab6a03d445289f313e256540ce958d05a20714185810f283d56364528183114a56d4aca819d2b1a56faacac8a52b6a06740fd81832b1b576407a89f113e65634a0fc19d283d49dea859326914b56d4af4819d2b2a06741f495ed040a188445290ff0616575ca9a816104a61bc434b84c30011229689a819d2bda0814310914d00ee007c1c582d5285644542f886f127b2058418980090f5a49dc3c6c7550f1a2292af6c19d031601bcaec914d0b96507ea2a91150716507aadfc2050c4256fc8a655039aee540c13355bf80ea56faaf5c477098157a6ada83e9033a07ec0fe819d2a2a57640c7838b05a650ac88a85f10de202ec05786970ba2171c01580890c91579e0368132abcb07f403695e388da0232af0ce7704ca3b3aaefcf5d11d63ee2aeec61d0f35576e8d791f1049d47a616187f0862f0c5c8f4558d80da5632aecc19d2b37010c020959aabaf06ac2f9830cabab0e442b680a0aba70ec48188b62aba318743a855cf8022037aae3d5c717d9))) (q (ReplayFast.packedGroup 6 0x56143ce82c101461c4403f86570efa196c99b955707222f2c17b81ff0c621b8232bc0a308f20d6c08382cb03060c8c1e380f523d24d841ec88530fd6165432b95fb25dd1c46051847906b6041c165818306460f1c07a91e926c20f6442987eb18460e8c2ca80e9017e4bbc32b877d0cb6555c5e646578ec21c8c17d8391012e4c9410e879b0b8e195c8c88754864711e41b3961d1846586c165810701ea47a466783230efa196cac8953a86471cac08342cda26657dc32791aa8597041c23c822b87ca222a083c47906ce34ac23c871102f64cbc3bf80f523d20d6c16f83fd184658741ce9361297e0f44426884f103a041c07a82c102bf1c0ca164107a9da05ec8f48209297e0e743ad958505be0c8c0428083190e284450694a30226028c9c7822b0cc619cc0cd88090f8a1fd4166810702be0b2c4204323a97e1d6cac28ebb1da635144208ca106460c847688ea10f1605bcaf054ed9b26043ca36c04102c54d863888f9182f6333a6c9d45f01190b367c88d930366210416685baa65f34ac6968ca10e2205ec611961d041203d48f488ed073a4cbca6582c0a65f1d6cb0d87b101ea47a46fe8ccf2ac22134877943f1f5e1aa4a6594e7282e344a388c47906d6060a23cc711166a11e2978c3c7025e547a23cd32f0e221d8497883c726c203d423c879d058247a45e6946d0efa196c6678395297e4d1ca78884f1bca379c40e950705861fc41048c22a98719040fe54b989b6140427f8549250d4bc63888b3525e151fe271856ea8df043caa852f1984611e4388936101ea47a4b0e82090f6a586c6678395268e53c4427946d0d124bc40558d04a8db1cac3885467a9da2ea29b0c17b265f4cbc0c15347872a0f5a997cc2301ea1c4423c87a90f425844104960f133d40460d7834e933f581c4cf8b62966b0b4440dc72b23e51c4623c90110f6e34ac0bd8711077603d48088c232c1e1d8cb0e8209073a206c3369361268e0ea459a82d1265d4d1e1ce875b2946028ca98881f11ca1dc43b685550e324d1c35353618cda0e74104875b02ba03141d7936111be2394420881f28d94d860ae839d0eb61dc43b6854f0e3205b43fd881d0fe20b0ca83481b873a308c104875b01ea4044b07871116c254340ae83af28ce206ca51811328fe4d8416887fb2906327aa33c3af02ba43ccaaa88412912059c64f82c31a26045ca8f532fa94647cca3f920b2985404638884792022551a978c81d04560644997831302c2358a808cc2301ea11e438887a523d2587410488ed29953db609088808e2311e43888e5582f61ec2388c4790f5a1c440c14c0f9636309c9c88bec8e23592407a8711076a303c5e78c251a5e2d9410496072021303e3889649181e0ed423c83e71caa3db4a515011818a40427b6c20911da0e74b0382d102c251fc187881b103e1c6487988e50ede153c7b694b916cd3db61688953098e2d3a72ad60701ea2c2c5e880c52bd2540c03a91f12945303e16880f5181e528a4a9c5830766254a607cb7b02c20c2c0c884c7181e4b7490596508e2334ac23c83e71caa592407a875b18462f341ce94a30226028c10496071a5a52dcab68b6319421c443fd815d2c16206c3f88de928cd39561f0847892a743cc8778e5488f34bc43b1847922663db41e391ab223e193cafb44799a5653cc978895301ea060c8d594310c460f1c2ca87630d8611e4a3782d10226560aa37c95328de03d48f49575058253c482454f392a603d48f4957505821a74a798d24ab070c2c300830ea8df4bc407a895323d255d47b691ab05822ea4ac191270bf217f4a37558399a251ac666557592a65254978c88b25e1557e3988538aa9f11fc26052f1a5e234b29a3c2c323e54bc661192f101ea254c8f48bcd2a9e0e5410483b10eba58dc42691f305860b4442094f11c1d4cbe40e9347045635840c8932eaa9f254c667551980f204e2978cd2d25e234aaa36c2c328d351fca5152f181ea254c8f48c2328d24bc41608d250cda51b42fc9066a5e31c6410492f12997131c682547f81460584a8c51c7aa160b4c8e3546d8cda1aa4833912720d151a638c8ba9179e2f441cb9177109a213c87790f90ede153c2ba923b1776131c5e54409877e1022a32c2d128fd4d1e40e954f0fe14ad61c19532a3d3532cb1f8bfc9edb060c4a9c88b12a5267e0628d2d2abe4d1ca99495382f64ad41dd83e9052651944cf820912a62d9406283af0b22465c351826d10522004a4495832352345a4a9c99f28ca03d4b2092b507760fa41498f6d02f6254c8f495cd2c9e082459a83a904da595441251e9ac823db495a9465133e0eec1f4829312a60e743ad820902ba0ebc8f487fb0fe20b0ca3651e9875e51a40b6857723d151b67b691f292a703140bd83bb0ec6447c4a9946caa0f0c341c88191040e08b24cfcf6d133e4ad41dd8763223e51b62c891970d861b2408991f306260b54a36546581ea4ad41dd83e905263db40bd8b7b16165734a3283af018a03d44be8763223e0c341c881a5040e09b441495f11002520c5cf546581ea0b54b1381a528dd4ad6b20817b01ea594c95a8c2516ca34bc69382970412581c9bdc0c526f54ad607a817b2c82594c7b6839d18460a5c10492b516c22d9c35494652a0e206cb095507ac0e1d6c8778823287e1e0c13495c70e62541aa32c6a904120e743ad8385076a) (q (ReplayFast.packedGroup 6 0x32840018293013e0cb40c182b5199e53c41ec884f21f21edc12a80f505be33b4a40897d03b607d40f981e71d123b0c7808eb900c218342f181b91022457c0cb819b014e00ec73781611d39520607a8003065a027c0c182b50f6e0a4c66794f107b2213c87c8ced07863b7c70881e9223e546c06e92ff0b2623b4036958128d744440154ced872e0a4c34e8ced29ce07cc9a994e91e0d2ece1e1827317654e3e2ca80dd25fe1b3c90d9181abd6130c45b4ced8d3a33b41cb94e707420f5c42790f926a62eeca80866d212133b65d48ccd19720e7405593532c0a23925d9d38f072125f61e1827302ee4e3c0f98d5b072123b610c80b125d90ff60519466865b000c159809e85ef127c34e400385ee0d9c69582f712fa060c16f80030f6e1ec43bf83fd013e1afca528595078603d426380dd25fe450c40493ad116e0e2c0ea94a3022602f42608311009a15a48c084fc8007027c89b897d05ee0d6c0c18003065a03d466783d9109e43e41cb809f078651a488f80dd25fe164cab5816122223e6c4768bb3290233b4a8d84c301624ec42a6814d20c133b634e946b1a052ece5e5808526a652bc5d948ed898e450c36088090716086c0f181d50e0a0c4441fc5f90d3d0cb607a8a55010a0cb415084cb17650cb652a84cb2b65000e4be818305ee0d6c04f80030f6e1ec435f94a50e620cb441f8ca319a2439c426885310721facac894c901d120fe196897d0006027c3db82f706b603d441f83d910a61fac676483f83062ea426391431972081c476432d92fa03d4a5d897d03060bdc00187b10f6e0d6c04f86bf294a1cc407a84c725fe202408b81af065a0a845e6432d975231f465c832d107e4b72001d49f05ee25f40c1809f05be3b4c0f081ed03f240747fe90630c1a178c0b2825501ba3d9403081b91022204c8af87e50336000c067480981ba2022a4fc2f712fa060c04f80f5293e2952a5dcbcf0542334252aca5517520a94666549f81ba131c8a186c105160e2c10d81e103c60754744870501c61a7c73785f9293d51ce090811d16ad519e0818162a7671a8c05f828a92fb0dac17b48098d820a2a2e7c8af02cd11ee2e785c70ea90bfe20384fc85ef34ac17f880912fa027c07a946703064ecc17b87630b2a44440c1847b27674ecc16892ad077a0c3c087810902c20be4a26816f02e6394c1c7911085f300aca7a82192ba90bde1688bcd27660e5c38c82f914ca0e9cb1b884d109e43bc87c876d0ede19b42a78a590f0e1a8c17b53b3877a062c9d9816f2bad51a63d88dfca8cf0bfc66752ad82564ab217cc3bd05a21ec46fe839104325134a37840905f125f6168809f01ea51a4150818312fa25e4a26946f28cd51a616889f313e25134a37818328cf10240b7812528e600aa905c7b32091202640482ff199e03d452a94670f6e482aa33d4672b552026404838b05fe568404f538f85a60e340c7951b266f4444a7a48678c561d52404c80905fe03d44338bcf194633441d0839505420d846f4944b0722213c103881d28d1219e40482ff013e4cdc3b186bf223e0e4410c81830b2a219c187810f02124444a7a802b25de4d8603b828a90cf027c35f94a50b2a1d8c1c88219223e0b7c3bf951d11aa03d4385936110ce170c2de95830eaa043c08493b129ea05e2433c70b0b2a1d8ca76911110ce57743158202a6c31afca52870b0e5a53b4a7781c30c7e080a99bc2ff0f6203d45e68ccf241753c41509048942323d43c3486791aa176499589f113aa0a841b08de890130bfc433809e8feb1e2c3fa42ff85fe34aa392c21926cd0bfe50882d123e62844168809f076e0fa417f872510110bfe38c8a1105a2027c1db83e901ea0bfc3d687630722081c99b897d14b2564490553378f5a11ee90d872d08f54c960c6818b05112846695809f076e0fa450887ad0d9e4c9404f83b707d228443d68763223e528c08991f3020e5804a225325813e0edc1f48a110f5a1b3c04f83b707d228443d68763223e4c941c582d505121cb42c8921b222218ac9338755265f11f456b5325ac3a1c6404f83b707d228443d687630722081ca5180a31a4a482e1ce82a50cda2364905876ca59b41047f582291e59284604f87250d82298404f83b7259a063c50852cd94c2027c1db88d5061e0c34087810903120694933821900560704963828a8e4b027c36082ff94c203d404f83b707d21c940c7838b05aa0b4c17f94a321ba010410286f10c865564966472594c2044c04f83b711aa560c185818901ea1c94966c5d92946131caad526785960a240e185d8a2e34b1c1439367259935162fe869894230e2c169828d022a4b1a506c1c3051523563b3926690131eb43b1878b07221fd613f83508e2309f48fe46578d8e1b342ec447989b6152420384fa864704ac17cc12500550bdea26816f27290b2e3b294ba820f01240258312818f2354454409b8136031a04fd4a3020e1d84165818306460f1c04f82d1072203d499b9222813f041c19182cb03061d841e3911f059a1e742ca8c2301ea47a423c835b26c20e8c1ec884d10a6208c3e582f702c6040c18382f90efa0e4432d82070ca6087400c809b013e4bbc2b7811722e2149c3cd86a304da195c07095570dba2f2a32bc3d92c96214217bc47906b6041c165818306461d841e3911f059a03d48f4936107b2214c3e58c230746) (ReplayFast.packedGroup 6 0xe6caae90310d5258148ba95fd16ad267e1cd83e907120d7c824829f2b96303c3fd8825a1f2505ca9642e59a560b9415995a11a5a2f3469282a50cda419c34e8dfd2ba90b9661196532b0208244cf427380062c9c1398be0845b20743f882e504590b86893864f2c1505b63368209073a1d6c0ae82e104da2094414881d21f22004a97816d05ca591ab1cc7fb0ffe1fc441382c32c72099ab10c4b52c4153a65098d07179e19bc6934a13942619aca744a1394262f2ab2dc19f2cb559ceb248390ace303fc2b74ccdaa1233345fe566f8342094a444c35d111159b60d081fcacd7008c00e80deacd30f042c8965d0d861e6a808c6810d22525a1c0c38105864044133566786ba0f42b32c35f0655598e103824aacc31c3c397565fa23e0e4412696490e2606842ec565d8b221764a4b86c90f35596e05c824a8e2b1c5427182dcacb31534281565786ba51ea196c3b30659595616c8350aca30ab40df83bd2b49593e15681bf077a4492508c3a714214ede162835d276d592e3b282db072159262ea802905b9590687990ef22ad58fe34587a92265589e3518780ac3b0ab410980dd1ca5586e14f80eca6f70a7c9bd55cd99423ebcae65193858a0d748c9561387364d4ab08c4b5264d3336a84829f1999410e1f29042ac1f1d141a9560b8b7a1b42b02c12111e1580e69382391a2d58066118d25053e1aa483455fda82e3412aefd0f321de338c9b780bf2bbd1fb63f683d8abef01fc0c895fc851f07f41478202abd30d8c66755e1874e160c87b83d7017e213487990ef02d651249b781170e621a8c89055df8d460a42aeacb6319425724ae6d4171a2956de1f28f2cab671c2c3a855ab85660a2aabec3c12af956861da958386d20fa2ac0c2a52c1e30829bdc3af26f555d630f85d884df1c64137556d809607eaab5c79d285955863b083b9223e1e848d594310c4616543619552aabb586c5f683ad184d556e0df9120aaaf1b3c14447f5837e394c145838b0fe94e161de81bf05660da4aab880111e651249b787310d464e12aabc36905660ecc2c18ce302d602fc08b9551aaa2394aa4dc169022e4e2ca26878b2935555611082f2aaa30e2ca2655478d824e52aa1c2a107b154ee26f84dd05b90a061d0944a81370a0404d5531837e2022147c045051d09a60d78268aa4f0a5c824551f837e4b949c5816f1ca554760d7832691e30eb439d88f11f5d541e1af8ca0aa030d0c143513b8d9e44eaa78c27125c953563d29136a93b43cc87789530716455a137c19105e509ae137837b04d54ed62fb8252911322249da83d0a8f70e841ea51578766455aa35c3ab28f550262de872ea7df03f416e533d82461604195920d02d5499e15b83b707d1464e1e8911305e545162f9872e84eb0edc15783e884e7000c63495c518c508ae1fc83f309f503d6650809f9a5a1cec68a400380061d8404f822b03060f0c88f80f505a20d9c204944d072251bc0b98125043251aa07ac0f5294505de1ca822c81eb09d4001827302ee52ec3b0809f0456060c07a81610f6a1c8c1c585950786037490d86cf271e4dfc08391928e475024188427584ea528a17ccf2d267a3d7213ac00304e603d411581772976027c0c187b504ea0e2c13bc3c3228909d63b083c3271e499a139c1772976000c3b0809f0456060c1e1911f01ea1c8c39487750f6a165488893ef04e6058c1838301021e0424184932b04ee580c17c42738ec20f0c88f87230e5216548888273071609d2a40c6c5293909d61e180dd0d9e520414842738b2a44441e183912656086413a8273294a4bbc3a3938f293f535ca9380bca7df000c3b0822b030652ec3da859522221dd43948723013e0f0c88f93ef0786527a9f7c0030ec208ac0c1809f07864fba0bbd4bb00061d8404f822b03060f0c88f80f5056a5404344877d0d0a19ec37294d502ee499c0b1810f02120be42ea94f0a4cf0584a81417787860e2c169828d24ce005c0bb550387220c4410c81a3017954061158003013e1d840c187230e5253c2a79c4c1084a1352a78c5932222450aa73c395046145c632884c0a2870ad41e191431012070ca7d422ba2e208ac0015171a9e20b4c1c5800329760f9c04f83b70ec2447c53094e702c6043c8b854e7a976000c53094f105a60b541c594e707ce027c1db8761223e058408390dd0626069432b54f19036000a99bc1c1011207ea0bbc177266d4fbe88f80dd0b2644449f7932aa9cf1cac00154d78032003c05e54c98ea64252a5dc88b000552be3d09136a93f0e2c3be87290e46195c1449481838655729f7c657141933b62c183b302d5338e1d993ee92fb48648dd432d87aa43d49c8400392fa0d9c04f897d05a2338c956832d077a000c0df944d056a51bc1a8816f025e04943db8ced2902175c2e6874ea9034a8c3a785d529ae0b2a951c5cb0c4653440154d038cda395a676c763254646aa671c32d03052ece08b8168942719dc681497d92fa34aa507c2070d464dfa4bec32d0306000c149809f19da1edc66794f107b2213c87c9481141e25f46504a0faa360f0c3b18595286246ac88f9111176609d436592ef11da0b2c9d8875492fb000c196818312fa333c04f8ced052653c41ec884d21de213c87c94812a3634b47d7808501ba4bfc47684c319c6284c50793b0a9030e5c07a954329cd33b615a809e92fb))))) (q (q (q (ReplayFast.packedGroup 6 0x213c87c93531a0a02eca3b895103ce09441c782f692a3384417b476d817651dc17bc59305c311dc164d2030945024e13983cb000629541ec884d109e43bc049920b1a4a0b841b683cb0276060c1648c6485c3000c1e58a5528d243bc170906705ee328c612866d16f50bde17b818285c30b84b0042f785ee1db433691c316f51db61df8279984a1aa4b01962120d1024e0018c6504e60f2c6928a550006024c1e583d9109a43bc42790f9027634ac9a98d052b9a0db4708409384e60f2c1608d2504f229541ec884d21de213c001813b012657845b182c9877a0e9c87c875d1a560b245e646738b16517217bca132ac62f3a067c8130fca033a164c66d01ba1dc43b6854f0aaa08b4507878684f30ab413d827903b6077c0ee90931ee2423476f80e10daa3cf417b9090841b0f2c0c14093837e000c33982a720920f64156884d109e04ec87790f92bc2024c6338b8d164e19b499f82c881270e9c0df902107b221348778783109e43e482482ad1c1e0c5412a875d01262d944a88b0b0cda0832049c3d9109e43e442690ef20920ab40df9021062a0e9c164854f0afe024c68b871d825e4bfa049c0930ee10b261de81bf074e497c3c387310d464e2ca78816f0521024e12a90ef0f0606dc40987e51c1e1d74333865d0cda25ec06e88d31ee20b2403080cf01262102339c1bf20420ef418a83a70eba0f2c0018c631a4e0e4c1ea884d109e43bc3c1867305262954ad2964f16c21a8cb16951e8ce709540db881121f220d452b81871c1e41241568bcb0ce608368db871d0e3608b410688d28ce719cc331937b24e51e0e30986170f05234e0c388d3036d4dee164871b2aaa21029a8c2470581328e354906921de37f409d82e120ce328c8e18a1299471d746518bcf041250fa8e1c66d2c5d449e877875d2ae654927c8c42d00f93d8e1c983d69b570e5c3b84d29a9ae4a7266fc257064d2d2631491c284e7027c1398cce906706fc32ac2b51011126602291ba84e7000c63282bf2b4205ec24c95450ef244cc2fc865b0d1609cc933835b0ec20edc5b187bb0caa328239ac7fd107a1dca32ac11d058a057488f8bcd1a5a29841cc875d27221fec3fe87f1107a081c1938391035e1c3ca384273800631945b1873504e655745e88c270caa3422139c2c502ba55743ae82730ff62f346078c228e6b55745cf8bed191e19561048297073202acb0c86548933000c24c8c65057e56840bd83b724ce0d6c5b187bb0e6a3284696811d058a4e443fe883d064e06bc36091248f770eac1d98ca48e6b0afcad0817b076e499c1ad8b63194234b408e82c502ba58949c887fb0ffa20f419381af179a0e643f8820727c51266b1282bf02f6568436980032aba20cc1ad8c2318ca2d2432d8b6302ba0314b2187fb0ffe1ff43f5883d19421dcc162811d064e303c5e6868d1a5a1264695864703de0e6c6d587f10146598a24cc1b3030e0b1487c87351a56297c682839b0aea1fc424c821104ae1c743dd88a70c6a3d8c4758fc0981f08241cc87f096930afcad0817b1066308caae8b49179a303c32381ef04a6028c7c88b62981f1c143518b631a5a337cb214b498006308c632955d04120a5c1cc8c0f0d461c1432381f916920314b0c87e701da02aca654b49ab5a2d22607c29704122d8c06293512c8520ce15f95a12aba000c0bd8c2318ca541c4198b632c861ff43fb883d19420b1408e8327035e1bcc10181fd00fe478ca33815290670afc1f483872b4205ec4198bcd0006308c63295072aba093c12680a302c2303c32381f11a523e4606296430ffe1fac6d5ccef010a03aa694cb49010a3b7a607d55d0e0a2d8c06296430ffe1fac075807f04060a14313914d1e9201dc09f8f4e94cb1a34a4248338006308c63295072a4d1dce162835f2b251a9e235925689330e6c3b943fd858a0e0a1c0c5bd0bfa5912139d55d2a66303a04fc2731f22060c89987790e321d84001809f05721a04ad08381057217e41db8213223e59cc1c8870f0bb2070c32b91248703000c6328d2d2a0e571c162955d1a4a308c5b180c526f654cc1b987fb0ffe20d43f582f507fa586a04fc77922661d840018381224e0edc15983e906b654b404f8bd11a52299433f8761223e17e438c8721234a070c24c82070cae0a2224cc00318d232941628b67075605741cc849902c6040c17a883321e621042ad91a6893332945b3811d000631a416283ab02ba0e64152865b014612643538dab15ae04da04fc00318ca000ca96809f16c554b62fc869b0c9e086c46a828d01f61acc0b1801323dd027e65082c5076604749c887fd107a0caca0b809eaa1b505c34d5127870234b4893952c870344cc3bc83b506d256841598d2d0ec20e04893d5d318450e0614985f9184254345b091272c0e338c16187ff0722209c329821d07021a6c00c8021282e04d2a79c58b29e554b60018c63193e0b14893c75d00062f2c610950d18c62d841cc82092c0e338c0ae8382933f02d40b14125877e4bfc06e8657025604941488219043644fc01593a30d3509ce7c8827303050b961de81bf0766160ca26954106a109ce1728d2b0572000c13983b707d234946328d2d0736084c5b195a52c82075446f824b26a602ec6824273ab4209ccae38d25133e0d6c611829f1bfa449c5b380c5023a3d944758fc4a24f0a7c13995c7058a) (q (ReplayFast.packedGroup 6 0x4c6a906c16f0201482e879956ea38f2ad414a8aa4a38715cc2b88b54a2870e541cb8988a20b15ccabf50fb89b62b5c2528530a0bb15cc2b88cbea05343cc8d34f99a23e537c1c84e0f90f6167a64bd10507b1258612f825b2051252e132905c926f0e5cb11957e91e300bc07387d690770ebc9cf476d929624dc96e896085f74b7454c410f821e1e94990410f8d7a16443b18597078e529488f810f05f620ec0899477222223c4977876d296a325c2658415116e13f4693c5690981325e265854c98432374765814b1f3123c60b791c69077043c3b183c7223e1af4a52859105a21d0c3a483912a6a044ca51823d2222543c188482590f6168217dc951021f1d8c1e3911f0d7a52942c882fb271e037497f93bf021e1db46108824821f164435e82fb01ba4efc97f938f294a0f1c3b18013001e043c41d8139192e1d048a1937f0716058c396950290770b441a0946e85f71d8c1e3911f05f60b441c8883b11e2308635e94a50b224efc69348f181a6529c2e8950b0646530241dc2d106ce51ba17dc4c70b220f1c35e94a50ec6447c17d93bf25de20ec97786bd294a004c007810f0272149c290948b02c5237681e8ec5029a3e5217dc2fb23de528a17dc591078e237435e94a50ec6447c00b82fb11e21d1c3a08c2096c30e541cb8aac91e3164423d94a705961d5447895dd21f50bee1e3876316c20bea224c543010a112217dc3c7021e1af4a52876308f6529c1c882fb1c1e528a8dbd4d307b1383e2cb804d09965962693d2ef064611fc26084cb116d33362bc850e993f14fc6634c97821e132c38186fd02c653b4631c04b04093086a51810715ae1cb423e85d896c3043ca5184db009a2b5c28082fb297923c691394a290771db4412c019017a528a3b6c52d2a9e4ec200cc0192959095e1d7815d04ad0ff61d7943a859b0b340bc4329a34a1de2142c2610fe1095e87988391082059c130832682db024c57840a5858a303a049c28502da0a4c05280930ec644dc2c88ccd232e0eec1f486c30d92447c3cb835b06d61cc4aa98257053e2f8458d8c2517da0eac1cd82c511e21dcc60b88251075095e6108b61193e318c1fe82570752520c162920d06510ff66108b611a4e327c63183a902ba1d6c1cd83fd29050a1604983c102da0a4cac1876c82db0a1404983bb02da53fa39ad473192d05b6052816d2b42024c1dd83e906d61cc489b8c6516c6308c65083af0e6a520a385c3ab0e6905b6142816d01260eeca7f809322661de42fc87630776447c38585910ec6444496c416d82da44dc0494c538c021cba52cd17f069505b6052818329760ae40528c530d4652dc0b64a57acd6295c2ec416d9a4a31945e68b63184634ac1d7816c94ab01acae7808c93e717f40d6453780ee4532166ca0f072104f6633813c850b02940c1423798ce58d2052d4bb012608dc0bd94312356188c1e38763059a447c05289f306da412466682130d8a0e44b2f8a0f0e2659249778537050a06842f881fc93e708dc0bd8093297602943b183c7059a447c52a8ccd0426394c1c882d714b20a9c4f98ca3833e567a52cca5912a253d252ac093046e46aca189049068242523b6d13719990b36a5d8093046e05ec8d583c728622954052904906da0d04b08423b878e1d8c88f82cc846f024c3b183c719460ab40bd91ab286252ec0528e0f06da56148109095141e0e44927823b046e3cf48489001095a1db40cc908109aa200c219930e9c1f024c3b1943123560f1c65194bb02f602947079095896a4bba707c315069a283c1a08391204208ec256876d2102135421992949a2f0d041b64a0f868e283a651c09302f6524a444c3a11111319e010801b01bd314e9a7809294af477401280de9427063c013801d026a0d62507c0fd12f527ce4f989f129e925ee38982dc91e30eac99e4123824623c24a8c0b528a11e0e03b914a86670314a1e42f78fce03ba13cc3b12a6509ce1de949c841759340b541258942140a049c0931a59027e132901c8127027c049800307960296af48c64812709cc1e58003014a024c15681251a4a0a9c1b69048824b084c15683cb1ca603740c14093812644cc13995090cb60f6442987cb024a3492067c39305e9029613983cb030609cc1e58a55019e41241d38093226634941ec884f103a213487787790ec2000c1b6820b037e09e45c68395014909e613983cb14aa033c824800306da024c3b087792266349410581bf074e0f64427881d109a43bc1c980a484170f2c52a83d910a61f2c32d8125aad2308a067c273041a000c632827307960b0404991330ef21d8400180cf06da04941e185f925fe049c35988d52a1904963a980f52129033e139839307960b0452a83d9109e207442690ef012644cc3bc8761074e06fc16080a5862a0f0c88f816504aa295432d85f925fe03742c99111179a0294067833311aa1a6c23b870d0249033e8108f710f0606dc03080ce814b082c0528230812709cc1e5800301260bdc69282a707b251a4905884d109e43bc87c82790306084c1e583c307220db419992fe84f30f2c69282a728d2000c10682a707960db41df8279072e4d4c4a88be118a608e423b8ad718b125461cb935312a2341432d876c85ef000c6928c651a56083414983d9109e43e442690ef055a0bdc32d895187261dc42a7923b18450bde1c9829307b2) (ReplayFast.packedGroup 6 0x373c30693091bee234c6f784f31bd6178494084f7007a3652469c60d00aa37ac92393cf1be51ef6453885b03da07a40eb81f108ca38146ec88d31c561ef40f881d703d207b445384651bb2216c4698e2b24b207c472488d31c56075c6ec87650ec609747229295062a230a9efc7670eca06241f986030bb1234e0f881d703da07a43b3856d0ace15ac0c483f51cbe234c7248b4906ae48c630084fa91a707c40eb81e903da397c70c83eb07ea376470287670eca0e241c681890e62185c18e835117d217642ed85fd0c02390c72392f70e12367c4698e4524624c3612d84bf1b0148c66ec831d0c2e01c40db8815110e1cfc2829297282a116c6db81491c6d234e12e864b11a52fa66ec831d071e0e2431282891c8a09745f4842708b62fac71b850b029e36dca0a8d9e9cbf0fd46ec8e050ece0e3c2b687650ace0e241c681890c0611445a485d91c920d44312831d0512391412e8be888cb01143b38765031211941fa8e5f0c06176430286250a52461c9ff8e4c9cbf0fd43b387650312397c2ec86050c4a4c348c38e1c9cbf17f43008e5f0c1a376c6ef86db2461397e29493091c9d11961c783892ca611949ef8e5eac9b16b43d64e5fa802397c7008dd1096a48846bc54018c1618346ea4e5f8ece1d8c2948e5f0c461b4436992bf1c3650047134e5fa61214a43b1964d2cb238840028e5f00aa38fca078e62acb30c74b1685e1252a384ab26cdd52c5e374a232c0450ece1d940c483f30c061764302862308ca14a49e78dda88cb1194b2685292cb21f0c9e78e2cacb34f3c002564d9c1a4f4c2ee964c88cb14a4984964908ca13cc20a849b1c9d594eb2991871c5d594e30591871bba14a49848e4d1cb2594c9e78e1caca71d8c02a8e3b281e3972b26d3cf1c0d59269e78e389b0b59246be8d7522c23612b24d1bf10ae4b0c6ee927f1ba9591e6eb8def258635fab22ce2b1c3210e46a856438bc2177c70f56378c321d7c44d9402a37b08948de4af78cd644e2573d63715ee19dc57356378cde19b4575562f8bc210dc904444d8c36189c0ff42fd85fa1132b16c60d0c715896033850d0845588e03d9621894a2b5ab0cc3a507260b141e88257109954061c59500ac23154ca3d56058d52463ab01c0c52bd158061d2857d233957f61ce866d227157a62be8573284157862be9138abab11dc2b755cfab9e575477b47df808646ea056c75f015a1f7c409413d82de04f274ed5e11dfe053c74e55e182a2052c7d455d5a136110c85a55d382923aa2ae7d5cf1dfe10e484f55cf886a10f477452c1805e4b02ae6c14d1f4d476630c91d89167121401c88b31175572e01f800aab8f46fc21150e9874e15fc87494d291eb23d492f55ad8af6383c92f518d8afa167c8c69448ab4715a427d559f8b0a4382a19c57b2865564e1c383e8a22f0e4c151866d222d560e08e83ab25b156063d58778a1fb151c87e52bba7721a5c3b392baaae70b14b02556f85464d1aa22c2d50cae5112ab4c397054619b49079346aab31b743e58892aa8b1ea4aa24f6d9eda3ebaa91d18d0b414dde33f9376a9ff1a3c393877ca8eb0ec4a1a540f8dee503a9f0c03b27c11c9606a87248d8f1b1caac480f80d2203aa1bc3b3286d437699290dca73b160c9ce533b80e64cea89cc573227147de1d68be6a03717ccad1493b876224ea7bcc57b23ee16727b0c51f2ad13d661d383a307422fd24b0c53f1789252e4a58f591ef209747b0494b92c2252c80d5469873a1dba72ac57b0afa15e45af470d8b2e39540c183e70dda1c32a28c4f3061d20ee062883a98c70e94a1d4ab7956e2a2246dc0c52a451c362cb8e5529fe4b7c37e8c6328d2518c10294750406068c26384cb0a9a528c26d81130b160264a2893bf0982236c38695029a4f162c29845638ac6349aab4c07908611fe63fc859eaa0718b42ec54ff8dda540c631810f0b2e53fc08994a30996131c37e8f310ac615a426d84c100f6080a798c4ff09fa1cb402684149e27150c67b4e6b9e6239ac73f80e71e25558e76a84371dad5576839843920f519662ec82170cb1555684b94df9dc6537c77c5451a8a21402735c0e301ca39aaaa7c56909fd383e70788f2a86750cc2cf51f7a3ee2232aa0c57b24bd4a6694c84c0aa7315ec1d38395233954ce2bd83a7233954be2d0952d8aa60f62a93c021002602f238bc2d50e2d53c60c494f0aa4b0e9c8c74c6398c61c0ca8186fd28c5318ea8184c70e061bf4a518c6323dd39562cb810f0dee488c72a54ff8df20f9ca7f550f8a862b92a86c08502b1540e08785972a05541e3459222aa070f9437b94ffa4461ec2856c57b0b3d42761fc85d50b961d4429c5097a12e427421c90aca9e3063412654eda12e3b8ca6fc4371dd5425e21f8445212d534e1cb9636950f05147df42fb85f62a1aa65c0e71e6d52f631f914ca97717cc2fb830ca96f0f642bd942ea38f471c56a54ad8e76331aa53caaf15820a5456f549d87620eb458a5493a7561df2a1ac57b28694f762e093dca91754e4187830d031253f2a38d1ed0add51a60c4818b04014cf60c4933ca8a3458c189543f882a00542ec410d85a604329e6c5bd27994f8e1d283d6956f2ac4a358ab6a6ff15cc2b88aeaa6f714fc2a18ce6a67f004400780dea67b062c0fd474387821d0cb2a47f98ff205aa96cc57d046a05aa927c76305a2))) (q (ReplayFast.packedGroup 6 0x187c29c89d31ab238346f08dbf1c664f9c71f87bd1cc5274e3f98389071a0d3c4e98a0b1af30e3c1c482891bda37547178b15863a3662505c38f07120a243b18a0b1b52377418f850d17e232743548c989417477c18e881710de58946dd8bf104ba36b24e9c38f07120a241c6834f1bd237446d78e011c120c942868d7888cb389c21c8d5a88b706241c68389069e07a410185f708061d9c3b293df0bb2080c23283f5071a0e241a789d308b6282c58a8d591c6610e47104b1593be0c741928dae9417350c6ea84391ba5274e1fa838d07120d3c219864709321ef46f18e6311a70c744ef47bd8ec21d8ca0644999ba236bc70088a31c1911961c68389069e11946a48daf028e380a232c5670ad60fd429c84651b5237546eb8de10a0e0c7c4e9446587ea107c2328dbf1b6a1f0c6d944658636277a22dc5670ad60fd429c838d07120d3c3b189cd1416288439d8e0d1bc20c6c6df441f883e353c71484391c2d107e20f8d4b087a384a20fc43508863532201c7650ec657420f4c76507121d8c1c681d703d207b4201845b0f7a0d3c20f961f08ca0e341c4834f0ace1d8c2b585310ea511961ab88d327be13d42328e01162a36ca232c35711a613d427984990c460e341c4834f0ec61d4c87e84651bd236540a08dac88cb50043b087631cbe215c45386350da61eb42324e5fa2ce397c6d481411b21459e6e88e092ce608ca72fc069113e36b41198dba91a70e341c4834f11a610dc6d88dd31bfe0c6c6f58dd3071e1d941c4876311860a2470e8d9984ba2fc26c4c4f71b31234ea00838d07120d3c7008ded1baa36cc70993150bc2215c45386350eca1b6471a91e71c5d107e3de845b080610cc0f681e903ae1d9c3b0841f2802234c6c48e5f22ce38046f68dd51b66384c98a85e11022215c89888a70c6a1b4c36d8e2d0bfa1a5c24f84831aca00e42025167886e36c46e98dff262a0c6c28688150282221c6cc873f09ee1c2470f4e5f9c6610dc7104d89808a0e34301841509e613d4187947703592c560a08d9a91a7159c2b5853928020e341c4834f11a62c547148e011baa36cc719831b27ed35e612e8bea9aeb1d843b187af08ca35ce5e98c29052a33525f4c4d123da1c123dec0450f7a100a58ac43b1bae37bc7018e3f2c9201a48ef85dd0db622b2469c8d3086e10ec70b48d39c52110470947bd886646ea24cc5dd0bbe590c9e78e4e88cb1b6472e445b8806116c219849888b707c40eb8dd903da38146db831b07120e3c0f48045080610cc20f8e2b071a0d3c44f92db050e37c46c0825b0ace05e458a881710de186403492fa883f01c4201843315c1100e0f681e903ae07c41c4838d0f7a215c2018e051bb237c420f8db711a638ac232835708b639241a88be91ec1234e20181f10f7a075c9878dd888cb100c0f887bd10ae07b470281d71bb207a46f8841f1b6e1d943b184651b02096c030875f036a477c302831525ee3922232c1f103ae07a40f684031be2397c1fa87bd10ae38146ec87670ada159c0c484bf1c8a184c12e81b708ca0c745a48e4888cb15ac918441f80ca227c18d82331c5606d49868e4488071ef48df885703da07a40eb8389071a594c201834f083e1834961846511a601949a282331af2382470192c5097e3802469c7650ace1d8c2b58daf1ae6234c6df84af1b6614c403487590466188c6dd48d39b6a0c743e18d7488cb4b0c30684651b5e35cc4698dbf063a49846bac1b71b66097425f8dba91a70d5c8ed8db288cb18349a2922b1c1a0d5c8ed8e00883f075c20187bd237e36a423294011baa019c20f44658806075c6d481ed1ba20114232807108b60232232c1491bad100e0eb81e903da1ef4b298465115244c420186050c1a35d4a00440383ae07a40f687bd2ca6215c3b287630806234c96181b925a2095418a8d8922ce4d7631492f78a5a1d628b3d1bf10ae08cc968831503720954961856d0eca159c3b1856b25ee1d6431188eb22cd4bde282842111d635f26c4c31503da3624974c8eb1af136263de885723be23ac6c448d38806075c3de91bf11a6107c6ea48d383ae07b40f487bd2ca611944549131008a0e241c688d306a235d43128ddd0db24bdc6c892e91ba611448dd52f780da5054213808c9aeb0e341c481d703da234c1a883f50ece1d942b5818927be17646e986011bbe4bdc6c894150a3e13ea201c1d703d207b43de965308ca22a489888570ece15b43b285670ec60624000935d08060fd4314852d16924f7c3ac8601062a35d46e992391bbd35d696181b704aa238c6bd92391b0d100e9ae800103ae07a40f687bd2ca61194454913110ae35d403496770806596412e84b51c5d59660db831511d5100e1c783890512188c9ef84031c2535d60eb81e90f7a46fc1c783892cb20a246ea8063096a35d2b3ac5210e9d59666ea80631aea59d4471535d83ae07a40f687bd2ca646fc42b935d2cb259dc6ea80631ae959de96180691af95966b39965904aa59dc03481b7063a38cab3bc38d07120d446ea816f026e59d628291c0acb30e341c49658ace738040348dd0acc70a24475535d808a4d72b2fc4ad1bb959661a888eaaca7215c1c4838d1b9e37a4306965306a237e418e91df24c237b40038deb08a2322ab29c8571bd24c546d691bf23b637b4469c457116d1ef60f481d703e2216c45387bd1be2) (q (ReplayFast.packedGroup 6 0x1d843b187310c4614846aa92fb18da311463790e918b51aae0f493df1a9e10ec3e18d590c46355497d9312848b4f7c302860307e607a431882030dde1d9c2b6856707121d8c1c68189048a350c6a68187169218941a88d591aaa0c7497d87f31a9e1aac4568dbd195227646a985dd0c96274c45492730e6610ac64c48ad83d20aec184814f1a791aae6ac87631aae177c3848ca713ba32b431a82b511522fc435592728fe707a41c684f51a7a13cc6ab872305da481c15d8c3a848b07a43188203115a09147168dbd0df238d2122c8ad0dde07a431882031b2e180c1f987670ada159c1c4838d03122d241a882450fe636f437c8de31cc6016c18e9185010a2b3a3f9cddb000a38e402d8447230909161c684f509e61c8c90382450fe522b637781e90c62080c6cb860307e61d9c2b6856707120e340c48d9b16920d4445684f509e61c8c90382bb057231ac66a835d194d22b69ef85670c0606241f987670ada2d242ee86051b4222b46d7c1511bad36860a88e3e9b37177437781e90c62080c6cb93df0c0a116c6ea805b115a38cc6cd88a710ae4b4418a8da11b4705447144da18ec614843a94d9ba7be18142ee88ad1c66188c4e98e2e915b22b49374d97a7be0fec3698dbd1b2e3754716805b0bba1b5471786231c66453c2238d9909ea052c6cd4d97a7be180c1f987670ada159c0c48b490c4a365c72d86d50009365e9ef862507f6365c7268ddd0bba016c8a784471b3213d40a58da29b2f1b540a88e3909ea1fce0a58da08ddf116c0f48389071a35246e886ef1bfe365c70085b106a24f7c3128e090c3e3814302805b0fe64f7c3128e090c3e381430293fd13a6381a6cbc6ef1bfe4f7c0f48d49082e365c70281eb0c7e187430d8de91c1a459c40b886f24f6380c3de8e109b2f1bbc6ff93df03d235246e8805b0c6210fc1018d97257a4fb47038dbd0df238426cbc6050da636f470392bd248d1bbe3778e011b2e38140f4832f1a91365e0f48d490dde380421c8dd103d637a46cb861b1b5d365e6f48dd11b2e36be9a08e089b2f36343748e109b1b1d9c3b186d104aa4962377c7670eca06241fa86ef1c0a17dcaba46ef9ba2116c0f48d490b62383430b838d07120d441fa8631088a080c37786251c12363495f86d30daa36f47034d8d80b61fce4538857037216d412a92e88ddf178430b81e91a920fac02d81870ece1d943b181890bb217f430081a51c0e382c6c687091152229c93988570c9606e470482550dde1b422d8c7650ec614b424cc6290e9d116e0f4876507121d8c1c6834f08b607ac2d88d491ba238146d7860d093238346cb8db31bfe1fcc6da8e010c52051c3ac851d1c051fce3b28763257e1b4c6de88c30fe6381a6dac60d00b6229c42b91bf260649826d9c1e91a9207ac7028d9700b61d9c2b6856703120fcc3018b491c024af49ef86231c12159c0c483f30ece15b43018b491c02014c0f48d4903d638146cb8db51b66382a6dac60d0bbe231431b8e030daa4f447034db3828e13cc7014d97888a10fc6ff8e010c524f7a24cc1e90b6235246e88daf08b607ac702838d2456215c45384991b2e111c2228e031bfe13d4a2892069b2f502c7058309027e365a6c6c7650ec21114a058c531c15126622d81eb0b6238146e88daf2456215c453860d03d235241228e07093210fc70084ad13a6382224cc5dd1ba236bc9158857114e1cc430684990c6e12b43f9c6d51c1116c622d81eb0fe616c497b845b0fe616c46d98db51b1a36f430485b124de215c45389d31b7136362d886d31b7616bc2228d8d0e06389a6c6c1451b1936ee453885724de36d26d9c7f308b616c46d981450dde36ea6d9cdb31b7a36fc2ee8db9828a36e26dfc6090c6a229c42b930d24de36fc6ee530d9b6a016c8a74db39b6636d26dfc43f095a37526d9c6d31b7a182402d91df10ae229c0a28dbb1b72491c21f84ad1b6536f63b387611b7d36667148e171c7618949ef45b183d607a46a88d431a7e36f42d892fb1aaa18946a688a31b3210ec6a745b1a456215c4538815110e0c7430681e90c6a16c42f085df0e7e352c6ab850b09e6353a97dc7670ec21b4c36a8d531b7f09146a24dbda456215c453860d03d21d9c3b2818927be352c2f0962f0c6a35341fa85d90bfa354c36a8a0b895a35523f9c45b03d60e341c4834f03d21d943b187f31416587c6ac4a0b9b6a36f43148a0a9b7b016c1fa87670eca1d8c0c493df0bb2176c6de92f71b7e1d6428e92fa9b7f4d8c6df52fb8eca159c3b1856b0ea214ca97bc1451b6d36f63b287631b7a392470c87590886147471b4dbd8eca1d8c22384451c42385c28e87588fe70e341c4834f03d21fcc6de5269887e11147094dbd8eca1d8c6de87511ab136f60a287650ec61d446df47f383d21fcc6a18db5828a36a23f9c1e90fe6188c6ac8a0b828a36fa3f9c1e90fe6116c0f5838d07120d3c3b1862f14160c6c69f8db71b7a1d4a6c6c151029636d427a8d8c9b7b36cc21f86050ace15ac2828531084221a4437913111564c246de84f324d236c2505c60503d607a42b3856b25a2205c4378a0b0a0a14c497b8db3028a353297bc1e90842366421f8db72c8a050472fc4f51b3d36660f48d511a7e10dc0a08d4b09ea34f2505c7630ea5274e2ee93c688b70e341c4834f03d2159c2b582030806116c302863f0c36) (ReplayFast.packedGroup 6 0x4b5c14f93f1245e1f522ddc7650ec638844618e1c8b6b396425a8d8688b718346f585e10c7217848a9441f8eca1d841824245805e01540f387670ada1d942b3876103120fcc3018245083e116c5a48df928160c146fb445b883e18346f685b508b637da2dac7610ec6177c46286371bde1b4ca068dfc88b713e42798d95029a37ba20fd3df00b6229c8df841f1bea18949658dec883f16d46bb88a7237e180c1f9860d00b64b4418a92d704aa1d9c2b68567031223ac6d6922b024237e49ed8b491bd90c161828c52848b016c119802f25864f7c12288a711561f64960841f0c4a116c2d8c4b51af9116e017805b257a091220fc6031ad612f49878e2e848b016c11993df0c06014c1f9802f00aa07bc0f381e90ece15b43b285670ec2062418182450c462d247268e2f27a2126c71d869f118a53146298e58848b0c0c02d823325864f7c30187670ec2107c3128245000a1b9ca03441fa7be18bc9fe8e4c86071b6c9f64245a8164f7c31784b51b0e13e42798d71029a591a0f5c303240d032618a9284805f00bc02a81ef03d235446ec81e71be2016c0648e2b095a12bc7228d810c2608cc0728817243a1f6496440c9a68248840f58e44805f01540f781e91aa2376402d81e71be200bc70c9645088638dc2568e4504ba08cc40987e5095e360407280c90122359c12291591b6d091609f80ad82c2367a017c43300aa07bc0f48d511bb2016c0f38df10c064f7c8b186050906107c1228e2b087a38dc27a82e727f6359c0178e43044e039c0568d81105612d47224245a2c601540f781e70ad609149038305060613fc28f84c50a99107e02a81ef03d235440f38db708b638ac12292070606107a22dc1ef03d2354421e8e3709ea107e09f8d9e80af015c9e8824e848b180c12284bd1acd09161c780a327fa093a0f5c4b51b0101560f5824500aa1bbc22d87670eca1d8c0c485b127be38641f5841f07ea17642ed85fd0c0206847218e470b7614b43a745bb9bb2061c1c48761071a0d447248617063a49bc384881919562e8433185ba883f07ac02a85b127be37640f48e2b2c8a046420f45b1848a01540f58dd90dde116c3b1841f0c5238ac2d88753062a4a54219843d233238da465ce2b03d2021cb22843d0296397c71b45b18a4212660a88e36883f01540f58dd903d2080c3778389071a0d44724831d083e1c0c725441f9b7a390c3b08763194e32ac3368ba11c960ae43d741eb848a1bbc22d81e90ace0e241c6856b031207ac2fb8243093218fc30e86410c360d4420f85b10a5e1ef41f48c8b06c232ca2d8c5b10ec6322c67b8ce70e76398a2d8c7610ec61eb43d7817f026d107e1c6838906a206242fb8243083e16c46bc8e328b6310f42d887610ec659322d8c053071e0e3472084f509e64f5418c830f049e481a20fc41f0f7a119471a4499831217dc12181eb048a1bbc22d81e90ece1d949ef85d9093216c421986490dfa38d22d8c7650ec616c43a785211b4516c66ea8389071a0d44719831d139a05442348e28893316c421c88cb13b20e341c4835111a612643238a1c89331d8c24c8a810ace15ac39d8b15149912661c6838909312c5629787bd1bc527666fc8de1143a191c6c693411cb5232e2d884390eca1d8c3a787510a0a148418a8daf0fbb4a2c8ec45b18eca1d8c6e986190b6238843a787510a0a148418a841f24c249349ed45b19ba60e241c68731063a12661a889de848b0154377845b03d206246a881eb0bee12649ef82448933350c6a3838f07120e3430e861b06a235641448b151aa909161218d4d1a861d943b182451ab20464b3a841e8233186403487650ec61d3c08c8750848b35346a1831d252a10cc32486fd1ab5090e3b3876507ea55d202ac6ef08b607a41c4838d0c62080c12182451a86352c30685e10fba353402a800100c234ec2d883511ab20c7424c863525f622b625f8d54893307a42f0860d1152229c8988857036e095409e851f1a9e1104940405583d21f746a6860d0eca1d8c02a88a710ae477c9688d59062a4d7202ac1e90fba353403c85e10c1a01546a7851f093235648a7863508664bec94b8d5489331d943b184988fbb178430681e900d210dc8a78d590fba015495f93091a9e4bec6ab8d5b0a424c1c6aa47dd886e01a495e4245848607a43188203048a0174922843f0c161f0c3ee85ae8f8710fc02e92bc848b090c0f4863104061bbc22d81890f86374c709805b0c1a09149378857114e12b470e89d31c361bec6de47dda48e1b4c6de8e1a848b384c3b287631c4209142968629116e176c3ac843326151f0e2f084450e4644c445486392c5a181cb2f94008e471784355c44524d509163b3856d0ace388470983f51691090e37782450d561c8c456845b0f8603e46d782430fba177c0a88e3c8fbb10fcb1688ab02a21f6440787dd00e635fa456c4f90f85090e0f48631040622b49ef87610bba177c6b68e4f048612849e648ad8dde091435587231b5e10fc988962c8fe705346c847c382a2052c6ce4723848a1aac21f805d0e461f0c2798dde8f874f7c30292408e471aac12286ef09e64f7c30284f50e4500be01780311ab91c8e21f872302963692391d31126111aae12281e90c62080c377845b1a861aac279806927be07a41c68d570bbe13d469e872305da481c15d82b90f86232c6ac47c38526)))) (q (q (ReplayFast.packedGroup 6 0x5446d8915b1c2d019e0188007005e07540c4860300aa380402b8da280ab1d9c3b283f52a0500c6003802f03a607640f487670eca06246a88d471a9a0fd431685d90bfa354c36d85af114e22d45058d471aa2354c36d86070c9612bc9948d3a800f00bc0e981d903d200c46a88d470c1601540038d4f00ce229c8df80951a964f7c3158d590a0e470204ac0070ad60fec91881e9006200bc0ec8d510c16001c6a7922d1a7a013c20b83fb08e21784056805503a6351c03388a7237e4b1469f8077115244c41f687670eca1d8c0c48d5b0192354c04a8a1719e628548e885d91aaa071c315864b19121ce46ac40959a9e35443058d4700ce229c8df92c51a7e48b469e80f9082e0fec23885e10dda355493f88b31a7634e404a8a1d0055032637b87670ec2351434b8249090634e401c8400815b07a4018802f03b235440e98d4700aa019c45391bf0c161d9c3b086d30db6354c2fe8697048a120c6a5912b2595019e904962f0b5e176c1228d4a800f015401781d903d200c46a8860b03a6351c3b1800710de22ac29493091aa6355ca078d5a800f06243b28767000e07a4017803103b2354402a80571a96019c69f85e1015a03242ec80292596018c92e8d3a8193070c0e386271aaa49fc09e8d3a815b141420d406780aa00bc0ec81e90062354403392ca800f00bc0ec81e90062354402b8d4b00aa16f4064860b000d015e01781d503a60e3402b4055805e07640f480311aa207540e9838d086e10ec6a580571a9d00c620b802f03aa074c0ec81e9071a0154018843d2c8a38dc02bc4f309ea0c3c02b4031805e076402a81d51c0a017420b80cb03ce21c43ed80ad0062367c27a849883cf032c9ef860524f9032e01781d900aa017420b8e19006a032c056c02f03a607646f881d51c0a232c073814b015a359a065c05d0fa646fc06592891c91032e02e80530a0a107202ac02f03a61d9c3b2860b087e01541f9860323a21f0c3b38761248e16bc36980cb230e501c72640cb8ece1d84a038df280ab00bc0ea8055065e37fa02ac05d248a015470f81510296362470b40878eca1d8c315834d0eb1015621f860b00ba4902029c7650ec618ac3a7402f83d201540f3802f00a6373c6a180871ba6032c1978dd4819711140658dd7083e377c0d18de1034a502a0d1c7650ec6068a065c3f5088a1d9c2b68567031207ac6f08b490bfa18046ed8ddf0db6032c93241eb888a17849e981a5915244c4391408780a601540f38dcf005e07bc1c783890c064f7c0438dd50c4a0a246ee86d927fa112c25e9163049e481c1b58be91ae5021e0298055005e079c6e781e91a8606946eb843f082e4f7c302838f0712021c0188d9109f2377c2ef88c5114e46fc9ed927b258a14146f08da90c460d04144813d1b09021e0298055005e079c6e781e91a8606946eb808701ce357c0b087f2810f014c02a802f03ce373c0f48d43034a375c21f805d27be07bc3b28761010e1f5c3ec8ddb1156126c46293cd1bbe531462941a58c06117c17393fb1abe23c46ed40c983d24f7c9228d4a80a707a4017860d00a601540f38d4703d6229c42b92c31a760c1418a91bf083e03246a783031a9a116c21984411a964fec0d2445b8ad6116c9ef84fa88b70c542d88d591a8e0e3c1c486250512355422d825d084e302a2d8c7650ec6587a181c76300d210ec92a91d925223562064c02f03d2014c02a860d03ce351c0f588a710ae4b0c69d8305237e0c0c6ac922b1a7e16c46a6806926aa03222d8c51f097e116e6a3838f07121d8c1448d5504ba30c439d8c1a860b06dc930825d115a3532181c303062a0d0490a8d3e86071d943b19411118635349b28d54848b1d9c3b086d30db6501c6a941eb80a607a40f58d4b0c0600bc30687670ec2091492385af1aa61b4ca03424580a607a40f58d4b00aa079c6a3802f0c1a10cc12286350bbe107c6ab42458db64fec6a941eb83d201540f380531a8e00bc30685e12c5e18d46a686d91415068e314851d0e9d014e01781a300a610fc02d923480a7068c42b88a7102244c4017805503ce014c0f5841f048a37ac6f792651bed0916b21860d2c5a18d422384450db236620f5c7650ec207ac18285b483d71d943b083050c1a09140d281eb089637b2122d1b927f507ae0d2843308960c0c71641a58c060e3c2b582e709fe093c0f540538346215c453802f0c1a01540f781e70312107c0d283f300a6180c2da805708be4f441b591630c72091436d8634848b0e3c1c48e2d095a0a247268be90db2097461441a580aa107c0d18857114e2044898802f0c1a079cb2186ab2c8637ac70984ad25c238720d1c05b005e01540f781e7048a10cc2238445087e116c20f85dd034606940ce836b0b6237ac70982330b7516c62da916307e64b5c12a818927a218e496186ef095a16c2377cbe91ae918e630681870ece15b42b38ded1bee37cc5a484ad1bf237d45f487090daa274c3258a6921d917762ee80571bd5177611980571c2616ee2568e1c80af481c029838f00ad16d62ee85df1c9e4ff4718445b9bde08cc6cc424580aa1d943b0830500aa079c017824508b616d42dd805b00aa079c017824508b6229c11992c31c3a35ec25f930f1c2516ee02a81e7005e091422d85b5115244c4b21926a8b6b590c02d82332586183496883150c6e16d4a0585bb006a) (q (ReplayFast.packedGroup 6 0x159c1c48763061e12c41fa86fd08d21c041f4854d2b42078cb31909c86630fcc70d83f51c5a12c4721843706621c0c72b4d4d802e009405e47bd8ba21d842e1869f0fe61ef472b4a718ace12c49df482b8f8e1dc22f4c38f0bd10cf619e882a932f44441c78007049512c6258893b94c20c3e2d4830e896329c42588d4f162912c64cb8d5d0af629c425886a31a9a27640bd8b151275265e6ae857b132e167a6a7c4b113b229c46a7493b9c1e4dbc49d87869abb28c45404d5989ee0c2a4cbc4b10d46223487789969a9f28c43518a3713fa353c54047818af61e026a7c5712a49353636084b094e3131c2584a3d8bc200fc31949978f0e0e9c1d886c1132d262e1d2956e8fe71fcc538898b0cde28f2500d30f10061f4a258ca31096127a61d183d6915b55642d0485f86f60dbc11845e9800e0932258c5e90b5212c23fac36f26a512c66a68a610962172c2e886d10bd21a8c2e18761000e1fd43d9885f13d2353c34b8a011cae57fc3f947f594c20fd41f987f500ce22b46abc433093200c2456ca610fea019c1f283e7115a27a426a48ad800e11ac102485f87ea38d41f9843310bd1fd63fa84c3115a27a23fac7610ba2170c34b87f4806300c4b224d4fa2221d8458a45e9896244441878a611a9e12c446986a30b5e17442e586d113d22c542e1869707ea0fcc1c780070fea1ecc72b8e271c6a37342f48a010fe60934128827b02c2378c90f8da694032804a928a848feb2c540bd8d510fea167c4b2c57b0afa25923fac88d111e43bc87c876d26de1fd45424d51800e0e3c157824c93d3234c2619111142e287c510838f000e15cc2bd918f2bfa0e9c4b989e9055e02ec1254d4f8ec6353625891109a9716bc50e47d7855e1f5a6a2c14b1f15350e1cb93529a7f0e5c8cd4d3d98c643d49de4d398746467a644c53f233531b629f958290f3166c43c8892846b14fc11a8c6298a714fc08f92d88aa7154c1ea4be9821e54aa5a4c79d2b112c562b9857114790cce1d78332948754dc1f4486b9fba3efc7ec8f5110d63c7a4ecc7a90ef227640b184f70b5e132c50e46f98ef21be43be4a318ec64a924c7c98f2aba3b6a50ac36307a914a61fb83f30d1a14a2505c68b28b5276600b80252a8a1ea486980bc87f30fcc1fc84fc939b0d9499a498faac610fc222906e92eb0fcc1fc872b0a0123fe3da809291e30e5c91b48d38ec24442465d42b21fd23161cb958691670ed41a74169817e05a219ec33d222122861d39434867b08ac1f983f90a02044c4e080071b9a0fcc71385eb07ea38d43b185cb0052007c2ea82eb1c2222cc219854926861d3c42d8e63237e22846e08139067a476c6f148b3943a22b61fa8e3507e6217e00f8017011a1192415c3f707f239842b745298176128a187c52909a614a418785af002e0fdc1fc80250e02169437984d1121e281c2b78761071e001c50f824d12e602f433b80ab1ad114a62648529061d1fe6157911c8feb290c96e898e861f13241874331800e372c7218e4d1ad21f846f9430f87ea007c00b85ad061e0cc471a8e4b011a0cbc6ad47f38fe628c433b89808fe719ac33689748fcb161429847db8a8629823ecd0551fde08a479747d7876e47123eac5e923791f4e11294028cf30894b1b463787821fd22d7c0170866007c04683f307ea18dc31c86790b5d1ce641288e68b5f0fcc1fa86370b5e18e233cc6fd2b9d18e684b843d088e110c84c46378c721ce437e86370cf11ce61f983f52b9d1bbe2c6856e8c6f0fd41f986370d5710d421d8ee48cf30fd41f994de8c73170c2e584330c720fcc1fa94ed0c923be231cc5c30b9610cc1fa8639086a11043248eec8c73170c2e5843307e63b8c1fa8ee10876192477246379dc218a62208eec8c0b247c495866d11fd180e2be83ab0ff11776b0885a08b77192c42f45b59136002a2d7c4330a53172c2e18648897b0a9c1ec4499803e005c046445b875e580a20fc29d22ed10761629664866316b41984401874e0f5219fc53f14990cde3b1941686630fcc713830f8b4a4442182c33706610c0e2de85c70d35091618e825d036d07ae2f1863683d30e7433685730ee1079e327960b0d2d04f62848dc081971c0cb2640c980b620aa056d239225246c204ac7650ec618ac19f875080cf169c02bc7610ec61bf43d64031a4d2353421b8d4a805f192c36a8678800f0e3c1c4838d03d200bc0ec81d303aa00c421980070c5a01ec9ef8067012a354422180571c6d0256219807b0c5a0e3c1c4838d088a110402b8d4e80cf10cc03d862d071e0e241c68d4b1c32111c70b8057a2823d8428e9404800f00c4003802f03b207a46a68e2b088e111471480571c2500c601781d9000e019c7158031012a0694056800700ce00bc0ec85af1c5502b6056800700ce00bc0e98ded03b238ac3b387650ec21b4c36d86d91c5a38bc2fe869727b2130c48740ad800e019c01781d31bda076471580310ece1d840738d65015a1b4c36d8e2d0bfa127c34b40ad80ce001c017803103b238ac065809480cf062401780550bfa025401881d303b2019c6f88df301961b542568df480cf062401780550bfa02540188067015a032a033c02f03b20754018818900aa1804033862d01924bdc70240cb834a16ba064c56b22b613ea056c6db0db212b4726409580ce00c4003802f03aa384c6ff862d028a) (ReplayFast.packedGroup 6 0x457c45486352c5e1b6c71393cf1cad20560038dcd2366495c6d34245871e0e241c6862d1ec20d4c8a09134810f09146f181e5048a378c40a80871c820e2446983e91bfa001c1c78e4b0882389c2569141279e39743828e57049a1b5c6b948159c82384440b818b010e01542ed88b703ca398c0038dcd11a637f472593d31152457c28c8d6f008246ea043c7650ace1d8c2b58087235a14ba043ce411c6a205444f80871cc6240e2838ce6913f390470888178292370240ac01703161d9c3b2843b086a392c71386210bea1762122ce411c22234c1228dc1102a38d444f91031022457c481481587120e340d7834f0b6206bc00385670ad614cc8e581fc848b06bc0038e1111a637f41c4838d048a20544438817116e398c1a88617063a07f400b87670eca472c30f85050e7e1c2473085f313b6176240bce1111a637f47208245102e21bc408915f1c6a476c481c0071b9a10ec21a8e4b1c4e0c649e78d6f0332395a276c0070eca1d8cae8910e848b091471a861924c213b43af831504aa23ac6c54245916e398c30b82450ebe397425f8d8a91a7234c0fb8e4b1206243c7208441254e389a487c90303ee392c0ee8de311a638440038dcd07120e3492b8da72366200c42b93151b8246ec00980471c4e10dc71a83570a3e0d4409c490383ee392c0ee8de311a638440038dcd00e201b471a8dc1086e10ec44f8e271c8220448af91b311f713d46d348d391a623ec0fb8e4a91f7001c6e685e31c2223ec6d39349236523ee708804324ae46ec0388dc125ea38d2469c1dd1bc521ae3118118905b0d8c69e449789b6151c27d404d82c613f427f804d0bfe125c20a4825a93243d413c47bd854e46722eac2231059170e00b85fd27b112c60099216867f005c3a1948084570a849a340179276005c29d833f04550fe615386e0867f005c29d833f02260fe219fc0170b2e170c2ea833f0e5e234c2c7858d0f79007e153952e802f005c4fe801f1ab90fde1d3857b0ae634fa00fc92507ee007c53d43f7874e15ec2588573072e511c8cd889905360a843e789a7130e2314b2789de803f0e9c1fb801f13820e4c1ea8529904a21521fbc11312e90fd61c98a1487e70f542b8942e861f0a4c14640258b121e5200fc01713fa0d8c4e0401782f6007c43588fb0a52247c00b830f14c20fdc1f980bb1462128c4988695076624ac2b994372c0a240a00fc30f14c221ac48a857111f6005c00f802507ea037c518943712610fd61878a6110d624542b88529123e005c25883f507ee123c26089030b220ebcb02893090d728c443580170962243c157848f017612cc4cb490f82f614a4487495b876650ec29f93a6921f29ac4ad8a812b8a269a435c17b146214a400b830f14c229ac4ad8a81146e0ecc8188571286e269a3f9c29f07624362018c3b500611f6e1b291788d4f15ec91d45d18762581204fcf65013e41a22e5c3b7055e4492294ca311502005c1878a6113b205ec2948a3112ca167c44690ef21e6172c10983b7057a455c4ad45cb896217442e585c307ea0fdc2ea8a570982132c35347bd94c21f6c19f8a8112b6484c50e4529802e0c3c530852916291db615f95a08b771fbc2cd45af8f42465a018c36526e900a633695e0802f1ef401480312222005c01280bd02f6528c187876d061e298458a85770b3e223c87c84cb0b1616ec2a685ae8edb298458a85770fe616442c5859f111a223c87990f90eda21ac3b8839b073a25aa435ca8514a21f1e1d9943a80531ef40189111061e298425885d10b860fd4014801f002e00944ec869b22661df43e38433017a05ec1f381630b1612cc09a84f7067e21ac4ad811f14991f1e18789d909a91ef60189111061e130c353c58b0a9a352a34fc3e707ca0812319c0c5278518160ae875d07664ad22f3c7c703d116ee4b98a0725ba287a19ec0bf27490cc60df95aa80cf0edc89740318ec21d8c1878331006216bc530833d098625cc50f806714410cf63b08763061e0cc42e885c30d321fcc2f343318996131c01885af0ec2287c4b9833d0ba2170c34f8d4d140e19dc198433d867a1d8418785d10b8616ec34c860509861fca302c7610ec6179e3d68e568b77132c19ec0310b5e001c3b0876312e6287c510833d0dfa1c043798dcd0933395c1128dfc867b0c3c53080678af657f450b40318ace172c538803108d2019c6a78009067900c63de87610ba2170c01884c70d3100c601887bd09060fd41f984991aae120c00384b107e616ec70e8deb1b8a386436a82251302133c4b945bb800e12c41fa85bb0c0a38bc6e386d50c0e28f22ddc5e7000e39146e48df10dae4df411285ba8c0b179c00384b1003e182c3028dc31bea00fc36a86328c0b179c36d8a3d0c66001c01a803d1a821a9c6c74499800e12c41fa83f31be638b47268dcb1c36390c36c8611007e17bc21b863280631ef453880bf0a761d841878a6107ea0fdc1f982930062126430284a31c5a386c72180a3086e243a302c5d10b861bec34c449989861ef2018ca7105261ef405f853b0ec20c3c53083f707e6196c25180a30062133c9d28604806312641fb83f30f7a196c25180a314e20a4c05f853b061e29841fa8031121f4e9448747bd8f7a0afc53887bd1a9e357c6b2846b0931359600382049abf1ef425885d10ec2170c34f8a711a9e0f943824d4f871e))) (q (ReplayFast.packedGroup 6 0x39043b285670ec615ac02f8de3235a00bc71a80551c8210ec2b3856b1cc614bc481405f8876001c6e685e300d2017c73193d3247e495202fc43b10d501560178e35000e37342f18631010e1d943b18055012a378c02f8d5b00f210dc71381f3279e37f472b86db018e230c18a92611022457c04840c7800e37346fe8e57044a0e3c1268de307123974144870504ba2df203cc05f1ab6021c02a80951bc6001c6e685e3005e38d408c86231cba4584063405f810e015404a8de3005e38d430580071b9a00cc21f81190b7a188c72e805926ae4f6a02cc0071b9a1d9c3b0886910de457c455889703d6087c36986d50d32395a02ac02f1c6a01546ad843f000e37342f187c324110156731808700aa017c0f0805880bf07cc0434059805e38d46f1806d000e37346fe805900be389c94e8d6f26b21ac202fc06d000e37342f184f31cc2502c40788a901f2457c03c8da680b300bc71a84370376389a02ace63005e38d404380071b9a0e3c2b38389071a15ac6e085390a1a01546f1835911460c9421b8e2703e64f3c6fe824d1cae08945ce405583c2021a017c08700aa390402c802f1c96234427a8dc11b4e07e409f8d5a805f01640038dcd0bc6017c6d3807922be22a440388b10346398c2568e5d01e612740178d6e81e718240038dcd0bc61d9c3b0863513a61b4c98b8e56805f001c6e685e30906126c72b8229005d024647d8079800e373401d87650ec2066c9f082df0676398202fc05900aa13d4720405980aa39040d18e63010e389c02f80791ab6016472580911b82147c8cc4091827e369c0038dcd0bde13dc73093432252502a02cc0071b9a187c46884af03ea37049e58d8b1bfa016472b80e5044a201203cc05f00f2024472540c783e637f2048c071010e001c6e684ad253a07cc72e8d6f0fc237f202fce27010e001c6e680c71c9611146ad8071095a397494e8d6f00be18b46f181f31bfa1b6412e81db095e362a02fc07100aa3904043929d1ade068c73180071b9a00fc1f581851ec212bc6e08d8b00be495c6d380f30122124c408922b03c2378a0edc0e30ba9031e0038dcd1c4e17bc01f80551c82021c30f88d11b8201e46ad93cb03ea395c6fe87d31016218c09f8da7080a12140b08d6e80f307e4043405580aa389c0d18e63010e01e472580c7088607e46ad40c7802e068c731805500f2392c30f87670eca031c0dcca190bb1031e29d856b0be613ea03cc0071b9a389c3048441018e46c202ac1a300aa18b430f8e4b037201e42238d5b0377011c8dd407983460154316861f037201e46f1827b048a356a0dcce631bc614ec2b38389071a15ac6e0853306b24fe202ac53b0346398c0038dcd0ace15ac0dd8e4b0bc606e49e988a710ae01546e08533245601ec6f140558346398c0dd8e4b000e37342f181b927a622a48af808700f209146ad8033112e09ec6f1818b00aa076c2fd849884f7001c6e68e631c96178c9e988a922be00cc0cd82df114e215c304808700b605349688da7062a45240bd836c848b01e495341b98346398c0dd8e4b0c12021c2238d5b095a4f3c2578e5d1cae362c4e981e1114e378c42b826500c206e20ddc0170ece1d942fa943f098e113a0d1c1a3116e37040dd8e4b1c82021c0fc81471ab506ee45b8dc1010e068c72082451ab607846f1860d00ca06ec2208e27095a4f3c2578e5d1cae362c32586d504ca4aaa0ddc8b71b82021c1228d5b03c2378c03280071b9a178c0dd83150b61091645b8dc10346051c72040879c22021c6ad88151c9609ec1748e35116e0912174c0071b9a178c019843f09d909ee73188151c960ba40438d5b1c22001c6e68817113e38d4469818b063e015489a8e410bf2081413d82b5088e395c72e86d519e1234e0038200913f178c019843f2412322c1af926c863f062c40b88151c960ba40438d5b1c2218b402a8f610bfe3704713831f088a322a40bc8151c960ba470880071b9a021c6ad838d1cc20c341758c4f187a10fc223831f040238d4720889f1b81205670880871ab620540a88e40902b0ba440a84031cc5205600b8e11121e0ba404380070ece1d941c68817061a313c61e89bd063a0c7c6f18dc10c423d842ec8e350bea1192174c2e9102a38d431680871ab638440a281511b823d847204815802e0ba40c580871c22001c6e68767071e1d941c688151c9618842ec85f30bea17c4a5d81df1cc2119472b8dfd049a0bac1128b88902b001c6e685e3010e356c21f8e11006613b69048151029622a47208da722be002c27b8e6085d30c5470880071b9a021c6ad803307121d8c1c68de306a20d3c45b8e3524c220448af800b02a2398472082e90a42066c31e85e31c9509160a28dc0810f38441c7856707120e342b588d31bfa021c035806f00e201b46c582871bc638d46e0834f04b60c6c2768e630a7214345f540879c22021c122890f102a07943b283890ec60e341a8834f0c3a59d240bc0070eca1d841c68816921f001c6e687650ec20b7c17591451cc120561228087000e1d943b0838d102a205e6ac9144902b100c7318e11000e0e3418681e51bc60c7461e42e9800e373417582e9102e3982122ce4b010e09141ab8e350c16234c6fe88151c21227e3168f60902f13dc6d34245800e234c0fe8e4b1cc6182404388d31bfa38441228e35102b001c6e685e3102a) (q (ReplayFast.packedGroup 6 0xdb24cbc9bd13f2284c1ad8983072a0a8450a8731142e255c1d2944b109a43cc4cb83c1077a29f413c89a2932f255c1d290f318c629240c5818f06b2265c08b8a7d02ce261c4e04a17831606340c783bf02fa274c1ac8a5d14ee05bc09785731ca6292469c89a2942b06340c78a1514fa1d8c98d4a15874e512c42690ef2a8229740be8997a1e6255c13c89971345284e99e93d7002a0074af1497f8a42153248eca1312fe23f4151891c9427242c4fb82a512dd282e0a08f8e93a325bc1b0896c937b26f41b58189137a063ca8a499193220ed41db8993077200740138133023a0d7c1ee8fd493871a8c04f825f04ba3d6a4dec98313860eec1da83b707720e7c4de8a7d12ae276c4d1875d02ba0b1460787fb04f224824e1d11f005e270c0c0876302f629742b98a7d12ae0ecc62992131491270e88f876114ed22ce08b88b2936f118c235850293633ffc82082231e7124161dc911e865b0cb448249ad8d2e53c24bfc2a1054e25fa4cdd1692531258e4f59373132925361ae83d8927b247406289a09167062c0c788b2922f00bcaea432d804e007409a818b07260d8c50383d5109a43cc877893d129a294c9b78ce3065a512435180bf13a21cc45279121122e20944cd493d940e0e4c1b183d5109a43bc0c5882d12c62554ab9857f047224fc92f89390e620ef45094905804e007409a818b031e24144d8893d138626dc4e383971a7a2094ae48991135a0d6c8fe4a07874a0e9c4b14a0194060d744f249fd9c22447a4efc95d078626a24ecc2b11415274e3b0911e938303144d149a7909a153c9734997877a062c0c695de930f1d2c90d49758e8e21aa2e1c3bd04260a341c882d705b2170c05780b50055126635f879a889b06fc8bc431f95ce2a94554866b1559041e14682e9050d02e64c38107076e0fa405c831f0492552a18fd2230173261c1db89752212447c10980b9049a06ac02587dc8173261c1db821312ea041ca908249062617e44cb80b301721a0c36d831f093257e42264997820e261c12483130bf2269c1db89750426548434b864f132d269e4c383b704260b2c4ba911f2a42518413d8997816a0c7a4c3c2132229041e1098975076e041c3c88390820f084ca1483b712ea084c88f80492a420c7c1f486e50b5a1b3c08387ac93031aac7704975871a001ca8a4973851a4c942764107833a084caff911522de1a443ba81070fb925ae9f5816a92cb1a54a42493baaf208c23c9c3a505361e4c46d493184364dda495c72b2c1124962b89600923f0a541e949158d9e123a487c08502b5240e29f859c91f704f43cb48d38e8e1d0408c48cd8afa236a455c397241e0f5a451c1112745227e2128d26912f0e9c1fa45c384260a1c88e85c3049521be10980af01aa4d9a435c58d0f29218e3cf8778905716243cb813d0f31205e36486c30231016e019805b27e64b4240ac61d0e260462407c00b0e12200c466873e9017024c48d48078e5652e4911413d8c4644cc327813c8c4b193c3128118900b57a41b791388fc31614971402d8eaa493c3a74017802e00b23eec01728891f0e00b948a8cb3005c32c477b802e524a36dc0171f310ca600b83288d6f005ca7e46b5802e4042191c01706451ac600b965c8caf005cb344615802e195a2fdc017290117be00b95ee8bb3005c35a45d5802e49da2d8c0172be1159e00b92c689eb005ca8544ed802e53d224cc01729b9119600b932a8837005ca7d4403802e525a19dc017299d0c7e00b90dc85d3005c9ec42e7802e4a3a13dc0170d6d091600b93b083d7005c9d541db802e44fa0dcc0172675068e00b91e0832b005c8d2413d802e1dea08cc0170bb100ae00b802a818f15cc2bd882a812b01bc043d29d010d02462ed841a80bf47fc27e405786c20cb2017c05f005e16b402b802e80bf017c00380911aca07f40378095253a058a04acd65000e07f40379256812300bc3b087630195017e02f802e810f023403cc04302c5017e1f285ad23d90166607884e80ab001c6a082251aa500be02f8087005e38d402a8e4b00b201e40038dcd071e1d8c0fc81f51ab637f418c8d6f0496039c1118aae80f307e4232405f80aa392c0178e35010e159c2b5807901220254201805f1bc60d0430c80c70a61024603c80551c9600bc71a80870ace15ac73186150122078c2978de3018f00bc71a806900b201547258087000e37340fc81f51ab611946fe80330bea13d41738da71ade088c06380f3ab8e200a063c0071b9a1d943b093e1032a398416f872e812301e402c80551c9600bc71a8087000e37341c7838d03f207d46ad84651bfa10f42fa8e4109e613d41738e611b4e0c446b7824b05de088c5c5407980b20154725802f1c6a021c0038dcd0a0a078c6f1805f1cc6141c39d8e4124c207e4408846522be13cc27a8e6127c2369a02fc7650ec618743a7405980aa392c043805903c6378a02cc017010e00bc71a80551c961d9c3b280591cba186c0fa8dfd0372001c6e685f50be2389c5008e5680b30154725802f1c6a021c0fa93411bf901560178e35000e37342f180551c8210ec02c8e630a0e106a02cc02f1c6a0154720843b010e1d8c04a8de3023216f402c8753062a0d0409e87dc80b300bc71a805f1cba0154720843b000e37342f191611bfa182c043850523b207cc02c80331ab5017e0178e3500aa) (ReplayFast.packedGroup 6 0x174c2e68a5712360f9c1ef898300b203144ae893326e6244488f899d898600ba4c1cd8b223d246e490932105820164266891a924324844ce898302f626524cec05902f627fa4c1c921130605ec485498382f62484160899d12dd258e38182c09243258c4c1892107960b0402c9143052626a4a168d731355258e4c1892107960b0402c91430526258c4c4942d1ae626324b1c05922860a4c1d183d7109e43e44c1892107960b044b18a6325ba50b44f54a63a85a2a0a4b1cd73098e258a4c1c05902fa0f2c160891b898e246a490c3e70582131c4904963947215c4a99492187ce016453b89211216258c4b7492187ce0b045318921298e260a531c4c7146528a608e89a693d7131c51f499da6e6131c4f5491b8ba617342e285d71236298c4ce94ef26e628a26b5d0ef21e6160c6b5816a93fb0f9c1ef89fc9aeb1fdc98c4d738ae654ca6b8c1172abd1e661e287989adf06340c482509adb15cc4554d6ba44a51226b4c4db1acf151c2994d65878624e26b1c1a12bfd35861cb80569abf070406d828a9abb521432d9138808b080c02281fc86930d241a183909ab30b5c9b842a98faa08941544d5789ba57526a7c2b12239004e009800f0271325e1ce82a3192e1dc24d3c3a52ade269cab44d4d86464bfa6a5cf9f027e3b626a0c16514a3165c1064979872629422b2c56512f108fe003823e9a7f0e4c4164d39807a1012355c43d0d552e261c29500962b0d7cab94815831e20523f0c5470fc112661e284988fb70ed43ed441b870e106a573c68329192aa60038d40954b001c6e14a85800e3732116c39904590c5e13283168f1b1e343a84a81830e4a6a53ec3a9283529c63b0955294d70ea48934a658c564a8a52ec3852999294e1b8941c94a30e848c946598032527a2ecc5d90cb122261c98888949b0e4c9db46b187821ac21c0c5f10701292600395f4947b17c480d477387561dca2d8c3c10b61106e1c7841a946f1634516c3bb0b5d23ee26d8549113d16be3d088fb0b5d287e1d2822a93a7484c50c49d1822e4b524ddc4df09f926661098a648aa7154c2ce482b8f3e20aa4c8c29313863e0c12d903492db06340c7876307760e4249cc76107210c8602c83210ba6171400a818d003a062414994f1049602ec34b89390996023249cc18b03121bcc0ff405980b2248248ec3c50721241650f93bc86430a4c4cb4123858a048a067c35d058a033a183d41714a50a0651e8a6b132901663b0911f137601642e985cd031600740138189050224141ee83df07c20edc1da8fe314a225b43688161128e04cc18389c315ce3f940a08fb0860f0edc4c88938850326ec02c818d03120c841e183bf13a2274c1408251123a196c34a8307140626544fb857b0fe50c1e4dd830714fa15ec3f989990ae228b24ccc57b0fe62922183c9bb135626644c989a10af615c4526428186420f0c1df817102ea274c4dd85d30b9a1b44183818b0bae1ed43a8913326a227c414089f7154a26824f8c18b203a3f14836809f064a264a4e9c0590d160aeca7849d1860e29724dec57107261ef24ddc9bb0776274a4ddca17064125e62b484b70a5d0a06153829f132901664de8059002a008c05e84c7050125b600e802302ea037a37ac70d00050a061838183002a008c02c80bd13a60c1c24f9399226501663b080590dea25b4263818d031e0e441e182c1050125b637a83208dff0e7c4e483bd078228f237aca5107be274a02cc761050201641ef911e80b30164190c3070305016602c82810ba6062c0c489d302c60f0c1df82c10642080453d86f886431bd437f913280b30a04183818b00fe07cc519896d000625e44dd80ab13a60e7c1ef89f103060d8c1df817107863c747948d631ac2512c4ea899d064201624b6c2930ae2274407887eb10a6224c149830713a60e7c1ef8183077e0f1c4b69347215a280a4b6c96f21ce25b24e8c57105260c1c05589d307be060c4b783bf078e2744a5b898c8f4f15f47284307860e1e9c8d191330df60a02183ca7113a60c1c533893d87860ef41e28a3714fa255c15383d9109a43cc9c889da860f05f4013801d13a62a141e081330f3e59ac1838ca712aa047449e8f52860f2a143cf91330cb629c44e983c1146e2a0415383d910a61f2ca438027003a04cc51b966b0796062c573836d060e058c9a88fc5154a2aa2573c18b2042424c7b88fd504ca2aa649c811d13252a1654289d2954b0a6c04f4a8193a62a041df8863150b0e7c4d18a7d14ce40c44ab4a8190c629c41e589d302fa0f2253dc30706d929c60c089f894d70ebc4a14a61874e0e8c4d547998b121e6248ec18d03120a4c528824b123929460c68189049626f2482c761120929264e983bf1492275a526c2a71493167c44c87cf21cd28f64ca890b13ee250c8188a0291df233406288ee928f063c0c4830a922326644a380c5122111361b3844c946f0d844ed4a318b124e22510c731119d287e42690f321de284a50ec57d234d28562e285d706ce1cba509cce327664dba4e0ceff1fbe04fc7d4493f874a0e8449f499785022482478c5730b390a064e081131382063c0c482810e560c42140ca7714260d6c4cb89c1142a063c0c4898313b60a8414083a1109a43cc188871911e2153c2b991a714ba05f44ab4a19805e505a50bc763078e447a50ac9bd13f127064cb8a13137a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24b419194c09263530413d492d85a20d9ca3784090055249e10982d7049a353c025802a920b0ef40df8289120a0e2c1ad82e4924b05d4280442f88ee53fc45187610ade355c201893109be01640f588ed2bd610bc0154921a82e11dc2c980dd25fe15bc6ab88ed09be100c2fd95192bd5246e345879d2265242e2ba90ac92130ef49c349018e4205d42018d5e91fb0d7c1b08c4691ef505c23348d3855a394a459c6f3224520ae89992871d4a058a40bc3bd05660da49c3480b876a0acca26938b037e0e2c398962705111f7623b85930ec215bc9c784c70f6a44cc3bc849f09e2058a3bdc57121591b9e345870d2265142e28585071f911ae60a78e908d6f215443d86b58af615cc2cf46b18d721df2140c66b05011a667e48fd30a0e3f2a32bc64f22e106d612d8061036918d617791d5033516be2f18634802b00542d74625802a28b230ac015146d17ee00a8d4c8bdf005431245d9802a205a2ebc01511a504f600a813c8bab005441545c3802a170a19fc015067d005e00a80168ba700543ee4243802a090a2e6c0150bb1171600a877a8653005419445b1802a1ada2b3c01514e113d600a86b48647005419144ed802a1ac2269c0150cad134600a8a648807005430a4321802a17ea173c0150bdd09ee00a85d4848b00542d841eb802a159a0edc01509e906e600a84ec832b0054201418f802a0b9a0c6c01504f5062e00a8244831300540f54175802a076a08cc015037102f600a819480b3005408c402b802a00aa013c06524c5008e93c8778803b050c0a78fb8802b063c0c4818d132e092ca78801500b202f400e86f127ae0f940c18a170f6100760c78997031206341258059017a53c419085cd0bae007450b8dfd223e0efc0b8817507861d4437389f0803b063c0c4818d132e092c0b080150642007401381832b4237f47cd8133223e3f141ee81412091005602c8015031e265c01180bd831e174c2e280bb1359008e0c78997031a06241254015831e265c0c681890496063c0c58015031a00740c4802309a6134404680bd03fe1bcc12645a3821e50b2196d1a721ea439a183c5710c050a062ba88aa831f063c15a8280831f0a0402c8293031e0cb44938a6d060e0ab44ff82552286168c4ae89df10162a0c06e86989017062c0c6857b074e0f5c42680dd21de4ac414845a39312450c2be90f7124a262c05f8a39109a215487990ef10f6168c2d086991506274ca24850b149d1a660c5818d078a56ea196c18f065a1a64405832d05020acc4fb480b85020ab4159896f140615ecafe4699942e0cb434c818f05020ab4159896f12861bfe2be95fc8d330a044fb833587ce44da196c18f0b2e0f2c0c1818f05020164149832d055a0f2c2cb87b30786174c2e28015031a007401186990dfe534c19a8a73131a340c36d46ff872e15cc42790f91b561bfc336953313191bfe1cb85732a6629ca19ac3d929a60d8c4e3432d85020f2c0c7859700b2510218bc3970ae619b4460418f831e0f9c02c87af05021d8c1e2911e831f063c89b8280831f202c02c8293060e063c5018a8314e605f4503839707ae213c87c9353098a28fa0c7c80b05020ab402c83070502063c264802e831f05f40c7831713f20ef48a18a6700ae24f44844317928623dc49e8954831f17142e685d7031e1192183c2b305030c5c15c832d050222cc18b805905260c1c48489c913ca27844c989d729320cd442689d521de1a9a183c05911660cb42e985cd0da20a0418b829312021ecc40588fd0dfe0c1c4d48a8314da1aa41b09092860f29840c78573072e24dc38c90ff2a6629841cb83d7109e43e42b9892d14e6271c9a987bd140228fc2bc8e11060d1bfe19688b3120201643d9880b11fa298418b829306b60f64426884f21de43e448583972232196c4888a7326a61bfc51f4911872e35ca47ec8b3065a280c47e89f7132a0ec42b99604921726a454186a714d9240602c88b305020c5c149833513f10cb6196828111660c5c02c8293066a242c4b689011329242e140831705722722480c32d02fa0a4c02c831711660a04196833512da242c4a180c50526016418b88b305020cb419a896d1286175c2e285d30b9a295c00e8027026604742d68f5291fb0c5c02c82b913fd0cd60be893f066a249c4d4895d13c2031419cd0e7023a52aa19ac17d127e0e5c1eb884d21e60cd42a783388dff02ec6b7433992ae469c4ed4335872e0f5c42790f91156196c6b780bb14ce4d4c519432d942e060c15c831685030c5c15c8317065a447c2e985cd11661bfc3688281062a087c02c818b031e1ecc6f18e5d03060cd40b7834f03ea07cc50a8900866b260c13289a2865b0a041ef931c85030c544598317043e01640c5818d11fa0f8c0f98a1506ce07d40be82810dfe1ebc480911f066a0ce42c38d69065924066ad8de3150a392c73085df0c1a016a37fc7630782447a140c2810dfe1d8c88f48fd82fa062c00e8027031e23f41e0834f06a21d2c09a48fd8bae17142e988b3062e01640c08281098a1a5c6b78161128e1cbc87e832c91670aec18bc0590ba617342e2818b0bae248452b891b07c60f9c1ef89831222249c47e88f712021d6c1ce815d12da27f488f892d1bc60c5c1328909116654fa488c91b07be0f9c02c8911223e259c4d485d30b8a0afc34c8d031341244649085d70b8a) (ReplayFast.packedGroup 6 0x10b469342f585ea29e41bb82f508520facb1e8a350ae217742bd875d0b3e0fc41f7888d113215843e7837d02ba0fb21f5c53b0a8614fc53c8a7f1436292c3b085dd09b6163430a89bf0ade27ec1c9836307d6256423f8479084a061223cc12d031605d44c143eb8b1a15f41d2896b022e0474919874b13b90dd63368c9685eb121c4ac837514fe05ec1bb853f0a86121c50d8a4b13f625b417a84cb14d10bd64fd876905ea0fac369884b0f6e28d48d484072a26162423c44878afa1d6c2b9815d07de0fc42b0915486eb0dd41bb84298a7e292a1bac3770a76150c1ba437f885206121bac57b0ae61d6c1f883ef0b3e223444788990ac243e43e7837d06ea05743b7871909b613fc089837f0af615cc2cf888d21de0fbc1f8875b0ac20df4510878487db25644df817b07ea27ea1bfc945136605ec1fa89e686ef0dfc25b89a106ee121c2b9857b0eba0fc41f789070b324ccc1be94350e6215cc2ce889310ea0fb2224c4db125d0fb61f583ed11f205ec224894509b6201a2ccc75d0ae6121c2bd83f107de4ccc1be94350e6216642b9890d0b3a224c43a84db07d60fb4224880713cd16662b983f107de1d742bd933306ea167444790f90ede22643e7837d286a16e42db85b312822314463871e890f15cc2bd875d0b3226e4243894f02f625044f745998eba1dfc2bd8599144a528c05188788b3315cc3b483eb07da121c4a789190b3a224c43a844914120bd4203817b0f6225a2243c573120d0dde1bf8a4b096e26841bb848702f62564b1e859912260fac1f6921310e628122ccc75d0ae2241a243c377096e26840bd895f090e274c51d4487896e05744d0857b0eba0fc41f7857126650dde53c84b713420ddc4fd963d074e15ec3ae83eb07e20fbc49185710b322234447856110ee121c32d877d09f213dc70a49238b4222642ee87cf07ea26d21bbc4b71342248cb1e83770ae228d21bbc4b7134215ec3ae890706ed248e0b180a30ec215ec43c941713d920c63a680bc90570aac29c44b785ea12dc52f48078a92233a3cec16329721df22eec113100e058a25bc37f0bba20c453c8a7f0c2a27ec3ce8a69096e248c4b6801e896f1e74534858d0ec2136c2b7861513f620ac4ee874b2afa25c408b84b692e30e9496c8571282e28d2415c57d065a0a9c491479d8f3a44cc41587789293163426d83c7031652940bc84bf897e14e225bc4b70a7124d626d872b022624be2a484fe90630dfc52545dd949629fc4d08831124617744fd817b12b117764d0839712b224bc4df8363003e29a4ac585dd13b924be1e3892f06b60d844ee83c70e965672497c01f17d229a23cbc7970f361af43db492989321eda483c3f107de05742be9332821b138c093810c90e711242d08873112120c62be815d07de0fc43ad85731062223c47847c9837e35aa1bfc9a10f9224d44a489fb022e047c0908907135615cc090837f125e24a451d89e3012e27141b1801f098e29ba497c121023e045c4b68971125e244c520801f0f3a28ba497c761114626bc4d6892e935f228c3b0801f098e29d44d6c59525de26a64d495d492e30e9c4ee809713590dfe1bf8a7912e20e9c4d6c9bf0a520fd24d5c57906ed25c611d8a7e86ff025c44589e286ef167444c87cf07e20fbc1bb933306fa0dd44b8437786fe0ddc4b8c96d07a925a61f583f107de38947119332920f15e42b888790146528c4b88941135e0efc48385711282028ca5180ab135625a24b8c0a3139624341df80ab12e226ae4a88163021609ea4a0c39306c625024a4c9a10f9224d417a818292830fc41f7855306fa0dfc99949358242047c08b857907d60fbc0bd88f9128226b40b189c7129215c443c859d0156223c4d5893510ee05d410a84870cb60ae412749c787d60fb42d0889310ea11242618944935b15e40518879129202c405b83b507e20fb42d0888d10fe0da4666873106a60d5416b81c5005526ae1f883ed111a21fc666873106d24e4a43cc3eb07de15c443c432b94a60caa4d4c4df03b51f264d0857907da0fc428887c911221682312c5910c49269608181110216055c08b827a934712ec94681da93430bd452f48f982f623e243cc8790911265e216808c85eb060417a89fa932b08041f181fe93271e7c445496f9aea54324b3c5851ad10bd617a84c5146920b6017856e8b9f173c07742f5899a0bd4534482b8bf219ec2eb92108b1329ec83b42f592de162429d854705ea292a2c4c96f0b120e94264802f0da60f2c49195c512ce292c2c384db15ae5174026884d02260fd44df4589909629e44b78483079629fc431879f0e5626fc2c48393105a292a2c4c83713ba16243b084c907d60fb4445854706da23f441590fb22d241ba425c3eb07de212a17ac58105ea4654631498d895a429a4c4c3c50ba9212e1cb85751095261609088889307102c9d7484b8cd6212c9a9496f82fa25624b6c36106c625644df809713b9259e1d995c92876277453489fb134a43cc69f884d137e262c885898492bb044c87e495789b61d2c4674955854e0a024a3c5d709fe17fc9d748378782175217ac3f107da047c28841858b1e438207bc033106e06140a8814d028e0bd407b405b864a016a4a1c5912af524fe15d81a10c86081249ec1b902f124ce0bd8bac925b05ec66c4097a946044c168836728de0c2c0039465012e)) (q (ReplayFast.packedGroup 6 0x213c87c8a3126a6346a4a7c17d014d22c6458884291cb239426280a685eb0bd4540400d85ea0032421c2f51085211e17a884692830bd4939484585ea21123e0c2f50f81124e17a849291cb029c26688e492170d8464d48e58cba239405348e799f6531c5e148e595de05f468d88af072e0a9c1eb884f21f2236e9a98cfc915f0e941d18b18903f139caea47e98286430a3d1cc1b19360eaca41473d91b6469c5f5471b805e0aaa1b9c66b053e45d436e837306de440232ec0a70302331a2aacce3115e03aa1e8c3c10f4654aa19ac5a91dfd0b4e2d685a9213d08b606280ed0fce1fa487988771f6e236a053c0a71a2905de1cb83a307a2213c3ad95690cda082488b85550459029e690833505a6029c5778177298e25020bbc65d02ed199e10982b107861d8c2ca84990d7e55341c891250e260d2c3aa465dab4e2f1220ec3a117d505de577817715de10742f1c29b183510761cb85732a66348a18bc3bf03674c9c0cdc99d064615b41c794d882ef0f1c4a18be90e62306c14d8bc50ec6306c62e83a32932213442988390fd6254430492ef022e267420e8c9a814f3484169833503662bbc2b982a12a72029c68f94c719f64e3c32e40a7854215ccab48375062e07a4336837b06c62394473881f0f9621eca7381770dc2168405385e30336181c2a1916a8cbb2bbca63865d183233eca4c885510f616842a184c319c919762b989a12ad10b2616694a483670b4c5778d21129e0cd40d983c301ba197433382c917862f24187c2a712210b261cb857304260b241878d1e8ccf538c9c78bb88cbb03741e183970ae6510432e8bc31a3e084c187465d872e0a9c488917517921a8c8a341b3872e2bbc2b9873d0366242c4d682c9854e0b244888c611a020d8c00f8543098633aa164c2a7122251e468041b38b262bbc3b181b318322f0c67d83a3053602eca3b84771ada196c16441b3935e2bbc0d98bb917160d8c00f8543136506ce0d98c0d17be0d8c00f85430986301a0d9c2a70ec6164c2b983a3126e35b432d86670cba06cc05d82e128ed06ce17a949910a61fac3b1877f144631444a886090e364bbc08b899d191a22240d98a4c935f26bc5bc9479181926be577949910aa21ec2d08543135e2ee44d9c4c3176126bea3c8cfc935b306468f829b2a6526ae1d18c1e8e7b2bbc4d58d1a836706cc39e49ab8ae60a9c33588ab13430e8c60d49738752107246cd59111b10b4e4a78cc6851b0ac410983c328c20b2c0d4818d051a25cc084952105a615ac90646dfa8c653141b395848c1302fc06c80d301da05d4a6d40f785ea1b7436f865f0cd2182439e870901ee0bca4cec3232962266623f94d892e3559c136496d854254e24b4cccb17f61744662495f89864dea4acc4070a9a553a016c2cb0059253e0bd8334928b0e6c57b490b97922de42e88bc2913b03c412f80ea866b0cd40c1480586c252ca35ac3a11665198e879964127220ef463d45e585ea0e741d985730b3e463c446888f21de43e4a2494690ee21c2430785e50cc62272302c0bb0ff10cd668a86050d6a25146908b5b100a0cd42be8573076e180c48583e50b3e22348798c9b0c6f06fc31b48058afa15cc68f95fd0b3e2f2444690f3234e327415782130afa0da472980b9017e3184402839b0cd6357468046378c6e02fca4d494595de34845ad845b1835242ead08c9a8a5714aca3446b58c0a28ac69146058c0a3452319c6c10b9518163028aef121618cc1578213076e25145ad9641111a1ad24a2c21316ba5904446877b0b4233fc2a184c319d118ce31985731246251435a4923963217445ac490b8c0a0af44918213076e253c5ad96411215253e15e8999076e084c5ae8cff2c8222343bd492395de248c4a78b5a92172234485494f9216251644690f304f2306a485c90b1283131c67e492395de2d7460e827921e622343bd84c719fd24360ce911502c2290a302cd150af618146908bc52bfa346a319cb5d183a571468e4605857e18144918aef121a2d6c1d98633128234841ce815d0eba306c64d8279018a082453e494186b60ed4690839d183624be1d9815d0eba09e4062820921721cc4b1c46338c662de2302c60512472d6c9c28d210ae6326c301c11d0c05181660d8aef121a181409b891907ca244c7dc49199f8a244e5ad811d1935181657783b10c660824486860507ca2d6c13c80c50ffe42e47ae88270e62238cab882668c0b0ed410483b10eba2bbc4e68dfb16b609e406287fb0ffe42e47b288270e62238c13381af06b20b0c3028c0f073a317a319cbc712c218cc584490d98360a5c5e249078df644ca47cd2870a05231e0c7892690f31fec3fe87f1107a337a385c70b234d06ae9278365032a06aca7b4875874e0a74875923a90e70f0c89e430faa4a54cc351830e90971c3c0c6828c8d2b1a5488d8477017651dc27c84a28f93068c9b3479786b654a2172c2d106ce0b9238fc213055a259217fc10b05fd15962b28ad68ce70f043a584788b732674a0b45b7827a17bc297430b83ae0c2a2d9c4db0ce516663d08778897f529426d8595097e4bba2c4c74b0931158620784110bb226a413d84b7a302529217ac2f51341121e3db809288f316443cb44298a76017e224805f119d0fc62c7818b02f10fbe88980ce87db55bc3e4884c87d702c405b802a86fb17cc2f8877c86ef) (q (ReplayFast.packedGroup 6 0x34646898c172b8a2d5a304d0f3111a12de25b859f0ae234022abce5516b22c643f98b5e885f16c43c88215127100562c88014865705ec07bc0f7099a346c577866101ee331c195842f2266196c0be8989099221141538b5b1a46339c2c18085065a22fc304943d19361a8c4a78c5d017e0f641c9884d12d643bc08b88db289110be21785570992339a304cb5b0b060cb41728c9a8aaf05f41538433010a155c4a783d9236e213442980bf21e643bc3f5958f01462d6c0b1872519da4e449b7944902ea045c64d86a30e62178e0e591208aaf488c39594a3022616ac47c442f9312348a195c32b1a351076062833886572bbc07b842f0cc203dc6638aef083a348c4738587047622bc41b8b5b1836031464d87a312160cac3ff90f30e62209c42686710f291076577841d085f10bcae28c1a885f05f45ad441d8cc21e7c69140f79a2a03dc263842f198e107457784b7074e22643e7855705422f122abd347178910be33080f7083a331c5778183085e12de3bd8cfc885f569c34583a7112622643f587cf085e028c2f183f518ba03c403f86e6885f0e9c1fa956518b9107607b866105fe348a204d1a719390f4e05e877c85ff55ac0c14263816a00aa0d8c92316bd03de0d88aef11fe060c0d88aef0cc21d8407b89051a26000c5e08c590732330c1b183d9109e207442987eb0f96098c67c82c98b2a1d8445194ff1aae26a42ec84b725dd098e1e38595015619bc07e80ed0dba081c05f86a3059106c60c18cc715de03dc48281b11a362bbc3308bc503661f7467e426189be0bfa0d9c3950ae202ac337826128ae1564246887d0f9e20840d94261872a223c44c881d0f9e06ce07e837b2add06c66638aef01ee241468d8c1b178a0e8c1048395268e213c42a881d10f603f42d0895f19f904e62c9842e81fb02ac337823081ef2bbc07b80fd19860a9c68940fd95de03dc47380fd02720a9c68f86610e3e33ec2b8877b2a4a223435190ef2c9e269caa0413981fa332c57780f711ce084c14986610ec21c7c65b877b111a198c59f83c30f6a44cc011869101ba041a07ec18315de03dca7188e681ef060c33080f72c3a084c1e1893901ba4bfc07e813900ee0ab4143419b8d221a0402c40f79a2a060c07b8cc715de19840d88d1b0f6a222c62e81b306da0d8c82440f7998e2bbc33081b10306346c60d83a301ee025c62e839303360f5a07bc3a32b0a098462e80f71935098616f89ad06b60f6442987eb0f96488ca51865b01461b84078863100fe53120d8c18303622bbc47f81b10cc21d84577826107a604240d988d91a3e316c2bd8393233a15c434a8cfa83671a540d9410986ce0674168810928c906ce46c81b3183e30345ef857b137906ce13183bf07ea214c3f589510c1206ca131cc6104c631421e9c1b10cc2098446c84090f6a1de489994230e324d440b1810314f626b41c983d7109e20d406783d317d5102668f8c9921ce215434a887b0ef633ea1e9cc9d191a098e2b885d084c325a42b88695196d06c60c181b115de083c6638c5d0726306c4a783d30337214c3f589510c12066c977420f86ce0674168924f0213566420495bd042a042401541b19a2a346c33081b106da488c9a894a28363326c5778661198e10744d680f786ba0e4ca3d885510f6214c3e587eb109e20d400f8851058a1dfc60d8a470d2a182467e92ef28ae045c2ab855b0aba222452687f10362083c130826301ee03ba4d6c92b18b926ae5ac82a5161124de1de9304920b24dc48249a79a3e428c64c45e38bc6331a4d0cd1f054a2f224cec99d18320a945bc499d853e0a5c5e1497796320a7c5ac4971a24a219e1a5871310cd24de15082a5198924165d382a71785239e4738bfb054e3062473c29b053e3312472c40f0a0523661d389aa883b0e8c20e45618ec61654aea84df1aae0f1c2b045778aee3954455c7a52701210e2b9859f11064b723e8c2bb2cd91e9e60d8bc516b61e9c67e47498afa1f4446646b5895e11c2012c32b02ce1cc43ff90f3004a209c42686718d4625c2195c3a506c204740b387ff0ffa43cc413883d109a0caa19cc3a50671198669080a7098a2bbc32e8661014e239435a874902fa23641cb867105260a9c15088e716121b04482467195de197433080a711ca1ad43a4817d04aa26743698671298e33f2338c3a7072e0f5c42690ef177225dc584857526de512445589370c96183c38486710d5e4abc421499d874e0e5c57783d7109e43e442690ef21e62364473935317722d344d38ce326de512408b80bf0d46236e398955a91b30e5c46c94c7191a015c5a648d9973a015c58447499a02531c5e446b595de0e5c51883c502fa486c47382a711b61ad43a4899d109e207487c9353177200b410388d8933b26841eb46b5872e1ad41eb884f21f24d4c5dc8c8d14522d3246dc39711b623a43e783d9129f0d8c62e4661814e131433048878eca45f217ec7651aad094605d947707220bf412846618cba253c05388e5133a2bbc2668397110e33f44228660910f0a9c68f8b5900ae59446534845874e0e945af4661872e0f5c42790f9109a43bc2ba9353115624dc5228d1f16b21984338936f2892015c30787090e7e221c42246b5874a1ad24cec3c504261d8c1c886cf24361c4c4ce82932276449452c8866933b26744d0c3a516b5267667e839707ae) (ReplayFast.packedGroup 6 0x2fc44628c2e908b11a4101482f86c232aa341c36117e109463418250871319ac14f86dc821b04341c48afc904f560c54b4693918a2b3a224d3af23fe1122341c6930d060162232c465005520863a6874523b9061610982ad049504360c2947902191e5685a9061244240aa317c74d0c5d032e06586f7049d18ee1d385d3876247da182c0af0f2904362cb8183030a04342c784db12a2025c08985dd2946028c057818b00560c1429d8549005e15bc239893103b610b41c28387073e494c398837f286a168444788770ba601f403f87c9033a0a4c126865b091a34422e9c62b033a56cc188437f8ae615c4687430589b60dfc79841858712165c0c1830525fe136c4a881850a7615240178ad70b4211fc44c87cf19b6174c98080d903b605d431d45d39eb2174a0c2c4db030a227c216802f15ae11fc0ba804c860b05bc4a8812d024e0c123f9c3c312791fbe8448fd5028e3b7a3eec36106c631023e4c5a10fde03c21c4c5b907111e8e83b8edf08724202232c1a325d90e261c485730ae2343c4a884db0b2e060c2c787610ade11fc23e818b08ca02f421581850a7214ec39884a90af6163c0bc839f2a461e121c4c9510b2e060c1c4812706250e264a884db0b2e060c2c787a302f20e141c4839f0ade11fc3d3842d005605d408047a789b6163c0c285390a761cc4a1a47a392a2136c2cb81830b1e034c06c81db02ea04041c684a90add1e5605a818a8f23084c1568ca28e7b066c3be47258d160aec373c0b5033e094a347c5631a4d198e27088ce8c1f0e4cb2b4609a6ce00aa131c0af04c5174e1fa8c728aef183c1cb91051b561ef438488b88aaf01c49ad44b787ea2ca2232c7790efa1a2c3da438384260ac4125432b8496094c2f88f048627076c09683058316068c4cc41b1ab3244341894125833a4454129877529ed0456182888701f70634144401583620a4c330801501ee1ea43bc963f2a8a060419587612b420494933836b01f6549c1ef8207022a34542bb838281f703dc00a86610f5204941db81b10526568489986850ef21d8407d816288131bcc4ca438396b631745e28c9b1a4605748d38399058a0eac3ae8382880f070c19443df87ba0dac41741b1802a0494195866101ee1ea415b95a1026e2462092c0f70302345433080f7002a58fc19595450f4e2bba08aca2b01ed005633080f7022a44cc00a95a10ef22bbc0c08093080e058c195812507be06c41db84090c1226aa204c0bb048210220d8c1b1017626721efc0930bf2155c1db8721093e1e4420d824106050496330862501ed045619580f70cc21e8457781811a2a39541f08015080e058c3b081150efa049423283df009618040d680bb047a12dc1c8888d21e62d6c4668c1b0f22394c16b81ea87bf06043d08d150ba60f7c4ce89a1270a182639e88f310f6168498f82a512c10f7e2e987a10302345472a83e507c202ec12695ff07be12dc1c581b1053e22344a98d1e8ba725dcaff89aa88cb06043d08d15022a1df472a83e102c6028c232804b0c0206b405d823d096e224c3f580ed017e2d6c4778c1b11a61e42232c1810f42345408a877d1caa0f940b180a316b623bc60d84650b4212dc29d937b016202dc13093370055119644987eb01e201fc0fd81c30d8e02f21efc7a10302345472a83e507c202ec12695ff096e0e2c0d88c1f12a62232092caef0cc203dc1958407002a060468a9223022b1dd432d87a102c6028c72a8465022a478c092888d21de0f7c4ce89a113564e1439e43df91261fac72a83e507be2d6c078807f03f606fc2e941258b4212dc29d81248ba7223444990f30fd61f2c8d380f1193201fc37086310d3d04560b187a107ca1dd4232881b062604542fe85d3133a155e32d80a307bd11963d08e550eea196c1f283e102c6060405d86910d02090425b888d21e611942ab81b1119a221c60f80590766071c6b5446592721e5416b8790802b198407b83e72266101c0b1865b15de0604049829301460cac159801507bf155c4778c1a802b03dc33083df0029101e07b8609076e198420384650ef244cc2fc87612b4203ee07d839104322402232c0f705661822203c0f707ca0f9c331860902c20cac33084070eea1fe41848465037e07ec0fe94190c7a4e2a232c4070cc203dc0c081610c120edc1f383e50eea1fe418484f90e421c9c3b080fb0722119410c81c302ea07ec044939709a9101e07b83e507ce198c30483b702c20604195866115de1df4a51810b02221e544f98407037e07eca0c834f27160e2c16c92cf0511101e68a877d294604444f9865b0dce14ec9bd877d0ec21c94347840709f654ec26e84650386530a392c7910432194c0ba869b06fa53e2373c5a1111a43bc5ad873d0e4a05d40e08d5f0dce1a8c456473d8e7a2f123cad11b04261e44b2788d3110e4974967938a8f233454204ce55096e22348798b5b2c82102239ec9a1054a269ca2446e7a1de43cc5ac8a131a3d198e07b8609076e0054330460981ee0604195866115de198c1c383bb076a0f7c1f083dd026e024c3bc81b112ca267427b90491f8a052483041b19caa06c4304873c8cc703dc0c0832b0cc22bbc00a87910cc6130c9bd85a1111a43cc3738b5a8f232bbc07b832b0302198400a86630362395425b888d21e61b9e4668c1a83632d342b881b08ce3042c3e481748cc7)))) (q (q (ReplayFast.packedGroup 6 0x452cb0a853888cb21bc24787d70d9a02f43ce81c102e90b762c589230e2a1c4c5078751085614c2166c0cb021a0abc1f280b90b2e09dc2c583b70426569c06e871d0f5a1c543b082cd100e032c97f81270e3a043415783e501720edc109859704ee569c3d6893905ba17040968873154e11940cf827b0d3d09de065810d122a036c1578987042609dc3d28763076e0e448a588fb04a304344c3921b0ec60edc10985970e8e1d0412884d49043136c02f45358ec22b5a1a2c5350d1e0d1431595ec8ddf1d8c37747818a6a1a3c39886a30f011f460cd824e8f0b136c27e46f58be24ed2080c38b0202068a378c58d2af9109e8f5914d0c4e4b5213dc19f2b5d04a65b887491861032e065812900d6043415c827b239a47c406f824b070302740038ad684f7032c094810d07c2268c15c858f02de09ec1c084cb00d602340cf804104a61a1c3234381821a09ec065816f0b1e04a403589a30572132c046819f0082094c37889af221e1bd213dc0cb02de04342cb812900d60f844d182b90702109c046827b084f067c020824b04a60e2c978834f0f5a071c34889e0870304a408682b91346032c2c7816f0702022c1f0827b84f6138c2a4894e870301ac046819f0082094c1c0842721e21bd689a9252884f271c4d7842b2246494a094c0cb021a0f844d182b90b2e109c09484cb04c3162c49f802f04c2191a094c62f09b6032c0948549137104a606588eb0b2e18bc08689a3084e162c26387a90f4a136c1f082b9005e04a441586e58a761e12323c6470e8a1d342e64647a4a60d4c21589d48c5f05ec08645338b42167c2a1857b19ed109e2dc84db07c205ec2c584d50a9226e4212852f113e1d2c1a395a912721eb2130c07302de46bcaed83490de2080a094c93f18ce1bd409489490e2a18fc4d991ae8253162c299837712f656fa065c0cb0252109c2a480890116098405944818e961eb2213ca19025105e626d93c5132e0232094c0cb021a0f844d182b902f204a433e80890116191c4e5816302ea042c46d821509021b9434388872a2201640eb84270c5d19f63d484db07c20ae44f58951011a0714aeb834f0fa20d541c584151042598433e850102c2093a4f5c9e50fbe058a0bcc0cb021a0f844d181290f4a1ea44f6853b0a9227bc4a8808d00e2162c26d81790a721e1639889eb0af6548ca24949d0f0927ae2d0888d21e627ac4af8b1f2b062fd24f7c10d1346032c09489ed0a920ae403691bb253a067c37b825293db132c3d484db12a20234036806f00e21f4429a841509fa13ec089920093cf136c9d784fb01f21dd446d41298196165c094499780da01c487041298252152426a412989b604a4020894f00da02342318161275d04a6a298089011619c40b140cb8b7204341f089a30572165c4cb81290f4a1ea4065854913cd032e49f802f12ae032c37b86fd0716094c101819f038e07142e6893d2c1d255e4f289cb038a3e42094c4db057213542a489570f5a26b444f88cf0c821184098812913ca1d140cd88db275d255e2a4895693cb04c44e54997821a268c15c8597132e15244f289e78c8e26b24f2c2b913b7152426d89ad119e19043228461249653cc23e95a30bae02f43d64997821a0f844d182b90b2e00bc4f187a50f5224fc4f284150dfa1bb42c586f5040644d426089db08fe14ec1f885a1111a43cc87789e725aa1cc44f58b1f0afa51244cb49eb919a470ca3a8b7093cf279c03b89e9a292058a4f3c1610f52136c1f085012cc21bf41c8823d0d3d279615c800f033e1a7ca5e81fa93c7165c26a49e18716085c1a9874500b1277e368805929e61d1493846638b1655f43a586630bb127762c5842b094a25242b749db8b1613042b1927103a214c20d8c19d0361275e3e8834f13ab0b642e649d3859a1c5429749cb84c605844e4c1291ab1271e0cf89af24ea094a4e2c20303f617dc55349bf97c620ec59449bd89c6068c38a49b9846e227a4dace9d1dbe57348444465a5fe049c23284d4936701d40358202935f067c0fe48ddac96016235ccc2111ba054435c49ad840626ae2c5842509b643840e888ce934f3b2c0a48ea093470f9408649a187c20e424cecf4504a526660ce94f72229265e5fa870b17c92596ac689651d12039c78a4977a0c23bfc0728f7a92d3162c11e91e30e2a1c14253856e92cb563407280e31cdd120610b802b0902028232bc961049e195c34b4961849e17f412549238e2a162c4678923005e0e4238ac56b0e2a0e42050c02b04c602824afc5730ae2304a4a7c89f132e349a4a4c4e10e2a54d402c493d8252068c1a449238e2a14bc299842d22951f4632187d0923b57ec98049198b1a4e02485c3a107462ac2435c5d710d524161d383a11675240614d89e891fb1d2c1aa45898b1a162247cc2131ac923be3be932d03351e3684a91aa88cb076c059c465016600aa35ec217049d0c4e3b18213123904362cb8183021a1d8c2c684db0ade11fc23e88ef2b161af44a883c7285a0c4ca5283f1031624c400d810b0e821d1c2eb82ab06da058c3c6929d127d23be2cb810d03061d8c2c684db0ade11fc23e8951078e25241f883130e8e268c08591ab0f6e02f43ce48e78282422246dc24f04a6013c0d148d980e6452245cc57d28410c4e189827a9113222447e8c80915f0a9c14d8c28911323f41b18c3c90fb) (q (ReplayFast.packedGroup 6 0x43403c804d020210942c582b92b4205ec03e83e9070e328c26d85490a5e0464048813d03ce118c11b93ae8123136c212858b0a9214bc261844902c2195a03ec10d07ba01e4080810d057205ec02684250b16568426d854911f625442978119141e0244899813d127208fc03e8241046e058a048c4db020210942c585490a5e23ec0e88117021a0ae403c817b0986568400d92bb0bd22b5c253809f012104663b3932e820328644f1404d8572013204ac26302c24dc2044ca951512174454d407980f2130c50c8079821a0ae42cb862f00f20ed41b48089012a04040e3807522fe576c8f88961110e0ba40cd86f10f590406080806b01be0e044ce4101819607ec1018007034219049978058812b18bc044802f020201d404a80de8203022408682b900f20da41da862f0b2e046403591cd04f647c44b0874d0e9604043d64119805e18bc044933f021a0ae403c836903f6080c0d0912306aa046404ac09d15ad022608682b900f20da41da8597012a278c04580891396085c0e381d70496094c1c5838f127a27841a986910901085e15c8369076a02244e5808b01960c1c0d08425042e1d341a892e505ae182210bc58b0196040402c82170cad0c1e0fe8253065619040cd427ba5ca0d5413d91ba81971d14b2a4095821a01e42cb809513c6071415c83b5084a032c32281d9060e1eb42348461068a27944f343078b161e84abe85d9065613842f740cb85720da42a489ac812b043415c807906d2165c0fd82030342067c0658094820304043a2805903361af2080d65525ca1f42065c3690572080c32081fb0342109423486630f5a277c23e8534812b04341da912306a24b941aa82d713ca04c4304407993c618bc080859701960c1c89a908f21e202542c594f325aa11ac2b6899a8083010403c43078196278c4d1862f021a022404582b907c211ac23681fd000e06744de88cf113e08dc5078391047a058a13ac37d0c91032e08689a313c60ae42cb89da81232ad454483071561016e30b805a80370434065801b04ea0edc04884298c660e0ea21821303aa07041c195ff04c6592c0c7409181220434065801b04ea02ce1db82af0426596c059947701760614003880d03d502ce15782132cb621641db848f0fae02cc31381d52c96231c02c44278b160edc157821311ba06a40f584e30a924aea204c213076e1c5406e8761084e24e2048c10d00360edc109840901ba032c3c881eb2c960abcad0827506d61c5406d91370b1614144f18433084a12d42e581c303aa078c38995ff11aa0e447258e350046024434b4427855612ea011c761004644ca204c10d00361f5c0659137055e09d41db821311a60dac0f0871513c6109420484b92b2a0e42204c9e3021a006c3eb80cb04ea07841b5821311a60abc1db84250b1656542a489d284933c440738e78813f264404f401b8b72006a11bc08908d645244a7401b90e6032c086801b009b0dacac9890c8037006c265804c83cf44cc212858b0d1e233c03e81d1141e159c11f864107ba080a026c01b021a21cc06595a10c5e0134080c23711f501362cb80cb03ce21cc00d94f3084a15a423f847d009a0404044808b08c611ac015868f01f24eba080d13312ca09242a4807d884a162c34788cf03a2159c32081fe809b1094219804d0112022c235802b0d1e233c07c81d108521e52026c96502c210a42a48976803700bc00d84a915ad006e317810d13c658fc0178873019656840f3936b003625f4b10807c803758fc01795a126d625940b0804d00360fa41c2937104c610b403ec68f0dca4b5200dd5a107ba01f40f19135084e1c1496a801b04821d5a03ec3dd02c202d4ad089690c8618fc0f789dd1292102403e8100809b25940b080b50b1658fc01795a126d6045c8b48563098201342d0888d21e643bc4e383e9127e0e7c20a85010e5e172429b89d50af633b43c389c3163d275609485731a6d271e9b5896502c2045c01791690ac6162c260804d06b6168444887f7111a43cc4e3950d19da2d2a026c53b0099271e78985a111221fdca868cf692d325a40ff49b98a86302a204c4090499008e011819a935f190c02c499da35e47c412541e7896a079a4cbcc0b10762d2a46ec5e929520fa2463c217291d17be3a285ee91870ed444346d1a31654320f3c1e70996129c30dc02f15ad079e46381e70c361b443b385c28bdf279429c41e7918e49248fc810d10e6032c2cb85ef03ce162c3b0913304920ba446e81fe83cf21cc46381e70bd2170a2f7c58b12ca4924ad088c323f2265c89985ef02c61de427b92e2932f47e40f3899d049e07b4ac948dd89aa129c044947f04c5231e3b185c28f2b1e547bd4873857204322e1c4a715ad073610988592cb6070c46e81ea8397072c0e6839088cb261c3d642cd855e1f5c0e585c281671f5c0e080b284ef01cc8a540cb84ee04340658597059a0b7615783e501720edc109846509961eb449c84db0a9223ec467834705b912ee2c583b704261c542b784b901b612ec0f588730b9512e62c5848f0fae1b343c192930a71119643782af07ca02e42c583b7042600bc1c884650f5a1b0424785cb01b6073438a8ad712a212e40f58873ac961c4a0e6c2d9039a231a232c3b7042600bc1c8886f0b16136c56b895108fa119406d82ab03d612ec0ba964b0b961c4c49e8d588e27) (ReplayFast.packedGroup 6 0xd0c3c14627874a2412304c01b0029114622892f88bdf084c469444d877a113205cc2af017117ae2f58d388b87162c87d435d86ba58622d8c3a512d515de1c794b0846b160411a40ad888202b22b6c68b0ef9158e3b08ad708fe162c0978627260115661b08c9285330a64a23452587460e9458f44bb87460e9c1d28b22896f045c47d43f38ae60e5c2a943dd884a162c47d854900e645244a3852e870306243bc432b82ea1e7211fc01b047d0a661cb888f113243e43e78dab0ede12dc3cb83d4847f149456a40b3a6420e042828299003602cc4af8c2f047e0cac18a83dd07e60e9c2bd95252b5a167c441857687e73054a638b8287bb2a7455a85b115810cae195890b158215ec1f9423f84a202cc1958abc8167006c14c83dd016608fc68889110536471a11fc29907ba0e8c059823f260204bc2b983810b860e8c00d84bb155e529c2b6423f81660f742b9801b05320e04195823f109e215487c887b1b56167c2bd8aaf0cee2bb211fc537047d02ce1c085970ce60f7414c83a300360e04059832b285a4eec18f8d6c87bb0a6400d838107ba156425dc29b0975156657f937f16c2158c55643dd8702165c339838106562bea14cc38120ba0a645fc8c0300362acc5bb83dd05d3210c96e86770ab23dfa14cc38120ba006c14c8609025e4c0417483b10b87136c3d388fb0e350ba61748ade8533006c1c085970ce602cc19591ab285a2b5456e8aa30d460a6456c43f380360cac5588a9d156a0d841ca83f287030e042c78abd0c560caa1c0c62f0b1e170c315801b06560e042b88ae8870315ec1d18381052a2aaa2e1c01b0b8618bc5ed82950a6e344442987eb15fa17bc195463386c22e82317c58f0c1218ae097930101a6189e06c876109b605d408c882b10621e72304c32b15b517be055891c8ba7165c3da888a8b8708ec12880b28b6315ec421456d8cee35b22b3c8c5194d14de1d185368ac70a54a994537852a4d1a292cadd10862a8a270ccd50ba2336a224c66f08910e761ca891e85330e7414c917488930a6436e432b80360cac5d68449052e3002224c01b016611241958bad0a4a14dc270857b1086336229bc01b016611241958597292a13841744525865632f2240c88f2736224a195c4490166006c240832b09761386445888906da241c82444bf97b62ef43bd88990f9e439c5d044bb86fe12eca9c8d11298e34da25dcbd912222f6a240c4490166165ca4a4449803602cc25c801b0892102416080b30b2e41740c1848105d2174c8c78c010d523352240cdfd0b8646aa224c01b058202cc1308481089212e689987790bf2046434d44498d3a0dfc83384491a22244468744818166165c0c1878d286246ac29384a70ddd112622481b3298e54e469a44498ae210a4a999525072e2f543548b8088532f5c3358bdc884f162c4cd878088130fa45ff82a516ed0fa614f829717550f765bb80ab17f108fe11f8aac870346741ca8aaa868b0e8ca4c934717b10cae150829b16fd0ba666e8c05175e4dcc6604261854e4eec1508b7c821f16c40b140b3821e132c059810f0b2e24d43db40b38b2e060c08785970166006c265836d0f6a1edcac2826106fa09ec23681fa84f706b4027804b8096058a130c36d04c2010414781fd13e61df2130c36d0405043e2cb818304c2165c13d810f0bba1ec213dc2610dfa0d1406c82e90166162c195827b284a494a1a2c2610dfa165c17492ef0f62162c1b682610166006c37b877d068a494cad9862b051d0d1689a842d02190cae89a842d04f50ba6475812d04c20ba43868307811a1f7ca3642e9824e09842cb91ed0166162c00d82e90f621bb437b832b060e1302195c58b0b2e14942529470860f11fc23e821d0efa1acc91e42e986da04b4ac282dd8dfa0432130c5970306165c3db87b50166162c9cc958505ba58ac06c826085bb165c059812d0f6a56149cc87b70b16098613085dd04f70db40864261abba09d211fc8c5154106a609d8552821b07f457082028167006c4b14079827654ca00dc10d00f20abc1db823f07d202cc03c823f0036043415783b708520fa200dc10d00f208fc00d8185855e568200dc10d00f208fc15783b707d2084c0c280d501b6006c95c81a90db6109c017401b821a01e411f80dd017e44dc15783b70426006c3c8840903d64dfc57e964b152e56941d99615273e14ec4914185847e0434026823f00f2043410982af076e0fa43eb848f0d9a0754aff81850046058474f94b88397084c0e5423f821a08fc03c87a50b2e569c16e4251825e1d2c25f423f821a01e4157823f06d602e211fc10d00f2165c0bd823f0f420b7211fc0790b2e1eb490d82510626283c47d40798c5e098408680790036585c57e823f04f6543a11fc01b00f20434b1f82610c5e0ba415e95a1047d098600d8079021a18bc3d28afd04f60982174c4c726fd098603c810d0c5e0ba41f283b5057a0c1c52a8260860f2544017941707ca162c1da867d127e255c3238163026219c2174c62f021a01e43d2963f00362bec2b9823f2a1e2bf413dd213152d08fe4138ace846f2a6cac18ad2842f55940b0947c83cf0674a31959b03fa01bc3e180af133104f657a8afb128a2b1a03ec08900fa0ecc1d78ac082032b34ac18a9480fb22e4044407980fa043415c80792b4223ac47d8100812300bca0b84d480fb))) (q (ReplayFast.packedGroup 6 0xad435d8a0c83130adc1db80bd080e1aec31f81ff05160a2408ac06b244e0864076c17502c502ce2cb8183022a03b40598615031202ac1748b6e8313006c0768b0e822b2a5c076c597030615f42b881150b3e224c3e587eb111e21dc059858d00fa165c455818901da01f400d80b30afa15c42cf888d21e6469c4c38ba08313163445585710afa167c4c386ee822b02cc2cb81830afa12dc421861515f502ce05986e50f2902ce0c488930f961fac4478877022a15c42cb827f01da006c0598b0e84ff04540598b68831302cc54b40cb8b160da415980cb095212d42b78527102d032e0df8e5303124b92059c597030602cc44690f30afa469c44987cb0fd6223c43b8115003615c42cb827f01961bbc0768ba2819701f400d827f111e43e421288930f961fac43b85710b2e032c5ed80ed815619bc152848d01da1b7423980bf0d4653ca0c4c1bf0b160a2caa884a72321032e1db857d111e21dc44690f30ae22f5c05582b306d206fc0b480cb0e9a062432d835883131df4363818900b20df41474331817e1a8c198442580361c4a1a8c429108619bc69a427f8b2e04be446812f09a902ce08a827f0ae202cc57e4169837e4e2c1a8811702d22e2213fc88f21f2223487790f30036165c2128ced19c64dbca248117017e1a8c39894f3094a4b5208ac5710f06165c0c18571111e045487c827f0f5244cc54b865b10ee19f400d8b0e84ff006c38d421b8af62c3c44a8b6e822b165c0c1888d21e615f48d3888f10ee006c2b8807d084e086c3d491330cb609fc08a8ba30cfb02ac1acc67d091904563d491330cf61a149338761056e0edc2be888d21e604541c587a9056e0edc19484070d761d341ac828b022e05a213fc7a9226619ec3d3421b884e01f415b888d21e615f48d3801b0fa2086cad0882a8437006c03e888d056e0edcb20821b043243bc8798a1304fe338c05f9267056e07040f081e302ea25943df883f29711f4603e888d21e615f48d3801b0fa220ac1f28826905732bc4218ba2904f0adc1db857d111a43cc0df86c105124e541c580bf17660d3a3e8c07d0fa22232139c3e504e51f4615b83b72c820e3c87790f314260c042659622884f2234879857d234e109c57e87a9226619ec03e87a7856e223487990ef0f4b284c203c7a9080d109e03e888f21f2006c213938508491e0ea2b857d0f051e562b887828f1b0d8459c47838b3e15ec5b84781874e2dc23abc1bf25d6394a3a2d13306060e0239cd2dd19551c4e3898d368e5f31c496e8b908e372dbc96e8b0e8e274b745ed46ef911a43cc8d38ca68dcb15f4a2b46cd8b1a22aa34bc36501711576162855d2c5119f623985348b7705ec5b643b98a8616ecac740a587621d7405240b381120ee203ec07d182219f403e80b30d2e1b3432e86151a211b36574817b16a657146854697816601f434b8a2b1a211a5e059807d02f61a5c331c66308111a5e03e8ae916a64e9c13c467d80fa02cc574817b0e922d4a338c73903d113ee0bd8a9a80fb01f4338867d09f602ac61782e98ae20ba227dc67d0ce201f405984fb157d19f6338801b16fd19c62b880b300fa19c43a4867d26e605ec5b7467d8ce2006c33e468f82f62c3a33ec17b0ae21d245874671896e2bec27dc8430afa12e60bd8a96896f006c5554449945630c2216cc2f25ba2dfa215c5431769109e57d92dd1541109657f92dd155d102e5b992dd16250cae5b592dd161908de61992dd170504be2128300825319ac3378b1080fb01f409789b90ce23c4c1d8857b016604a43d491330ef2196c2b8859f2866223c3988877065504be05981290f5219c43b085710b42223c43b812f02f658fc89987790cb619ec194840b15ae0cac239874d091a08dc3a480ab1625102e09480b30f5244cc2b8812f0ef2196c2d0888f10ee51d4398832b8ec22b5c044847324e2123427b94da825f16844478877111a02cc09487a90ce21d842b8963f2266196c0978ac117062b5c05595c2825f02cc09487a92266196cb1f817b0ae21d8456b808908e60c042468a8901562c02094c07d13c502263b08ad708fe0464215842d017a0caa03ec4cb003612e400d80b30ec204bc03e853b09b623ec2ee85350232233c23f821d141e268203ec571084a04a42bd859f111a0c043388089003601f42058b1c860343bc879858b273a33b41809448881715c42bd859f0b160ee425b8b00877315ec2cf888d21e6162c9ce918d19da0c062b48d7080fb15c4094857b0b3e224c3f5888d21de006c21286710ec20ec42e89475231e1cc4351807d0e922c34055829701da02fc2a4842680fb15ec2cf888d21e601f404480bf13a233b2097c01b016615240974129803619c42b880b3089214ec57e8129025f136c46788fb0ec20ee4093812f0a6a046423f821d03160e44205898312f60c0427d4449803610942c586710ae216842248ac1185a2e0c25bc2a50cde02ac34b88ac889319c434785a1003610942c5857108920ebc25b92d88893224c3e58a9b16da2c4c33e84488d7b0a9433780ab10bd1126224866f01561a5e35184808d1f05ec059467d852e0a7c5eb4677963a560c5f746718c2a02ca331d21316a519762b98d0e8caf0e541cb8bbe8813150c67040a18346028207ec2a501f90986130840887d30a6c1f446478ed21972317c3b523a518ae2f888b28687) (q (ReplayFast.packedGroup 6 0x4bc026877b111e43e466a8c472c2633620d8c4e1180104be03e804d01ee14fc2b89321025e0a3404b84010c7650d2097c07d009a03dc3bd888d21de3ebc0978c8126421c940c2c31702de036406981db02ea473a097c07d009a03dc3bd888d21de3ebc2cb87b119021dec990888f21f2569c623932112a201f42b8859719b230041cd83b105761dc48c7865b0d460c5c38284cb01b212bc321854d1966105404695ce824b2b6c026c18502f604bc092857100fa005457e804d0362086c2128b710ae214fc2bc859b111e2074629958306f60dbc07e8ba284370dac59a41b18a7e15e42cb869d06a2086a097c17b024a01f400a804d2c7614fc2b885790b36223c87c888d21e6102c11b9583255220ac05f9546824b01f400a8afd009a04940bd812f0ae214fc2bc859b111e20745ca8c6f165a1af4629412f8ae214fc2bc859b111e20745ed8b711a660a9433780ab07320f6c629412580fa005402681250ae21ea43bc91330cf61a140bd827b031204ba092c5710a7e15e42cd888f21f21c4a026c07d002a126419881b105720dac092804c8363165c3d6804c824b06c4092433180fa005424c85710af214fc6998c73128a34dc3b08330893315c424c817b0ae20dac05c812e89330af4b1f85790a7e167444790f91a6e31cc1cd87710cb617a4198c331195a560c239c17b16e10cc62bc853f0b3a2234879817b16e204bc95480bf059906160bd84bf08e6061403e80150ef622348778faf0ae20f3c59c807d002a15c41e7877b09322c7c44987cb0a7e2da458782a5015619bc9d283310db9061625f807d030a00543bd888d21de15c41e781a70ec200542bd83b50a42084c16689390a4f0b5c92e84068a430f3c24c8b1e836305840d844bf80fa00543bd888d030a15c41e787a902f60054877876d034d12de39d8880830b05ec0c2430b9602210c590421b8f5a431c26a846908d6114c22f90d51e0e42ec19790a4830b15c403e8015079e14fc10d817b00fa005418585710af614fc2ce888d21de3ebc1e785970f5a126458f8185167112662e88b68861711cc03e80150ae215ec29f859d111a43bc7d783cf06162ce434b8213076e0af444790f90ae22dbc594839b0ee2196c3fc8d51015e0b341c880db124d0c2e2b880150a7e0f3c2bd859d111a43bc0d382bd163e51d4398849906ca0b444e6870d00621f6ca0c830a893314fc1e78b1f28ea1cc42bd859d111a43bc1d8878716de069c15e88930fd6223c87c8b2907361dc432d83690932028c44e80850996265a24cc163049e042c46d81c525c911ce03e80150ae20f3c25c44298f521db2092c2b9024a01321a9c36b0171067e1278253071608540cf832306a510966548d1f18da2db211bc571046e102a206d41f111910265be92dd18551006a568c80846f02cc11b43cf8766314a0d3cfaf167104be5b88c311a4602ce1d78c5281170d8c1e7407d80fa165c20081a7016655ac04540b3834e1d84200858f003604bc2cb8429016610942068559080201f400d8ae9177a0a8497f84cb022e10244b78ce0834f100403e859708e6022c23981a7080111ce05984250036195c2068ae91a1e324c5de8d11054215cc1d0857b233910ae5de839516a6324c2be8427874a2012212c12f016632f2206c4250803165c0978182879f0d8461b4273a1f207a2097c17b01662d4c097801b04e602cc2be8d0b177a3444afe86151a1d04be0598b530166198c1398597025e1682139c17b00fa1b340598d1104e601f400d80b3079e19743bc91330cf61a142ee827b03110f3e2bd827300fa0adc059859f111a43cc87783cf226619ec3d28b52879f15ec2cf888d21e6006c36980b300fa0954200807d01664e145a9427382f601f436680b31a2202cc3d4857b079e2234879801b0da601f412a827308032d4c8d3840084e72234059807d16a60adc1394401992a273c2f28b9a879f19742cf423fa77244ca0d9c2a1036502ce059807d0b2e08fc04580b3034f069c03e408ba5fe486c36780dd29e6049c096852d0a42135423e847f0056175c206808b0c8a11c20d3c58f09321d1c3a086bf0b12246436692ff0b460374296836d09821bf40af847d08fe01640c581a705e70104102423f847e0bcc1e7840115fa0a840d98d328803006c5ed43cf85e608fc2b8857b074e167c44c87cf084e0f3c1ca896d2ade10041b08acc879f109c11f82f3003612dc25f82a717a50bce11f857105e6109c1e78395195a0d84a3d885510f6132c29943cf80360bcc5ed437186c631ca179c4270ae208fc179896d0ef622643e788910fee223441c83a7003601f405984bf052611cc1b883cf25fe132c4048117085606bca868327173111ce319840085e708fc00d8571084e2bf42bd859f11321f3c555839508020d84567423f847e0bcc059817b0ec2006c2c7859708531ed43bc91330bf21a6c328916c85d30f9cadb423f816605ec214823f01560ba466c423f95be15ec11f442980362eb2179c0b302f6336c2b8801b084e02cc03e842902f62eb42bd859f111e226441a88770ae205ec56d80ab0ec2163c26d85dd0ade22241b68473091a196c3be87190eba320462383ad056a0e6416282f3044a08846f288488853006c499842902f6337456f80ab05d110a62bd88431259109e05984258e3a01f2203c36910150d661b5806684ff) (ReplayFast.packedGroup 6 0xa7c58f419f8e3222b437086a30c624d3c1f283e703cd03362b886090a7e15e42cd888f21f22234879948918a60dbc617857115ee1dbc33b87190199063e01083bb0ec601f40c78213055e0c4c36789712435063e515818f16de15c4304853f0af2166c44790f916d2584c4df418f8ae2182429f85790b362234879948918a60dbc6178af71851008e0118ada82030fec280409b85a20d9c40d402382f6008a03cc09b0201008e01080790046067caf9818e8357048408f8a8c831f15c429f85790b3a223c87c82fb004228ac2b8853f0af2167444790f918a60dbc18f877115f5019e1dd82b30c6e019a03cc07915b504f608181110216055c08b87f280f3008403e8aef0c4a15e4515813c804701e4011818f15b506a61e385952bba52948ae847b296a2054188418f80fa05ec2b88aef0a7e15e42ce888d21e6063c1a98ab6831f02cc54b410188f65292026ca2b0041008e56d8079004201340cf802302f614fc2b894d5031e0402011c21307761e84a278022831f15c42bc853f0b3a223c87c818f1516584c54c418f8a7e15e42b88c532b060dbc57b8ad0809b01f40268aee824b0f045f440cd87821d8c1688391042a54d41b295bd03561f0c018807722f101e6010857100fa01e456d8763059a2bbc05f85790a7e167444690f3255212e203cc07d15de2b6c026c57102f62a5c0598abc804301f402683cb00f2033407b943911321f3c0928021042e0f641508bda8043013403e83cb01ee50e444c87cf0b2e06c41de81a905a2060c0dc835b255a063c226946f0042034410c84d1005906e61de83d90526063c22680d104324eb4311802c8353013403c8371009a01e4066807d079603dc2b88235287222643e78125035206c429f801f07b20a4c150953117ad06a658981a9165906c6092804d00fa0f2c07b943911321f3c03c8bdb0a6e30c20d4c3632a85049602680cd00fa0f2c07b943911321f3c29f857900f206a40d8820d14a20a3409281b9042f0d8465641b984260f0c165828d003e0f6469a82930f2206743b0824d2a421a440dc8106841b084ca1c88990f9e223c41a853f0ae208d43ee801f041a0f0c10b8939058631cc1c9860f194e2764137856c842f085c62088c518e9085e30795a7194d083631383f5165906c61e580f7287222643e781b1041a0d6c1b08bf5293224ac657420d87b20a6c61841cb8536439a0d8cf5907ea1f745f2829b07b106a602680cd00fa0f2c07b853f0ae208d403c8597036206a4b0e81ca83b30d8c00f41cb965a0d8cb27801f0d822db20d8c04d0b2e06c404b820c8363013403c807d079603dc2b88235287222643e78185165a12ec1fa40cd95fa01e602683cb0ae201f403c80cd01ee56b44b6873b03622e8403e804d00f203340d885712b5a1cc44b681cb089a2dfa0e5c2d10ef622643e7857112da0a6ca4c83d906b6206c5ec41b18ef615c4a9286a3079603dcad6873b046a06c40e581d90ec2085a10dc35b1255085e5f88b3907861e448a395210371076644c87cf0af632ac5f88b39051a04920e5c77b11321f3c2b883cb01ee56b439d85d10536526465383d906b632ac34582168213442c0848b1e83630f2c2cb81a9812e060a066c079009a15c4066819f0a7e228439d8acf0ae214fca2388990f9e22843988aab0a6e113455e419f80fa2bba066c0cd00f20134a8383cb0ba504961cb8af70acd033603c804d074e15ec2b8807d15de14fc45094470e76223c44c90f90f9e0334568839729a644143b8855305261e5a066caef0a7e0b4457d8571288e223c1d3857b21f20e5c88285530e320d6c87f40af83b245e203cc04d079615c403e877b01ee56b4a9288990e761a8c3e78897024a0134066877b11321f3c44b857112da01e45c8877b11321f3c44b807d079603dc2b895ad0e7630f4345877b11321f3c44b807d079603dc2b88235033e2ca40578be2833f1a2c3bd88990f9e225c2b8807d079603dcad687310a7e08d414d83d906b62ca41df82bb0e4a067c18b80a3067901e602680cd0ef622643e788970ae25494351807d079603dcad6873b0e6214fc4b683a70af606c409d81a9170a01e4480835b052624245ba41b1809a01f41e580f703620e5c3bd88990f9e225c2b895ad0e7630fc11a8185165506c602680cd0ef622643e788970ae201f41e580f70a7e0e9c2bd855323362404149835b079603dcad6873b0e6214fc11a83a718e230f414c951f17c50336026807d019a2b1a092c3a70ae231ac61e85d12ade2f8cb278b90819b0e9c2bd857106c60e4c0668552809b01340928cda825f02ac33782a50dc208bcafb80f0824b0494097807d009a03dc9d485710b2e1ed40e5877b111a43bc7d7877922660c0c2fc81b103061c84194841b0c9e32041e181bf28a9072e29f818c831f0b441b3946f06465132092c07d009a03dc092812f27524c840c7877b111a43bc7d788331901063e2b88bad180202ac14b83b9099632ca0c6cbad112a336206bc0af110e1a1c0c7818d29d502be1588213077e353c2f480af03960e4414380d7124d06164a88184825f01f402685970ef6223444790ef21f204bc3da821b1116165c07b8faf0ae214fc0c1809718fe100464187f52869086e0268597025e01f407b877b111a43bc7d785710436060c0d88c8104260efc49c823785ae25440dc83168437))))) (q (q (q (ReplayFast.packedGroup 6 0x43c3b085970f6a44cc3bc819f077e06c416894650ca61d141c091b5002209042bb92b902c610bc0e795d6836314fc65e81a99a162ba40ec8c54833f32f404d81b2831f043c03e80f6821f05ec006807d021e33f4006853f0af6063c2a881a903362cc20c7c3cf00421034598410f815e043c0068d0b0a7e063ca9186a6831f00346089385001a2d4a0c4c00d015e15ec03e8189031e15442b98d0d19fe14fc0d8905d033e15cc04b937f03b2315a0c7c189001a02bc03e86610a7e0084446888f21de43e47d781b103ce329c64a818f18f1079e006802111321f3c44690ef0a7e342c35381e7197e304c45088970e62113462b41e7801a008429f888f21f2342c0f4818f030a2e920d8c17b0313003403e81890ae6470c4ad8cfe83130034057810f0a7e0f3c0108b5116aa223c87c8189167a063e1d389111b561b5c7bc4189879e0034010888d21de1a9c58b8b55111e43e40f48b0704263ebc59883bd0af601f434b8b25073644e432d8d51059a149c1c840af801a34440c781b102f6003403e80af002a14fc0c4875303ce07fc39594a32a0e1be432c8c93177a2ba4090873b05423f0a0ffcc55162a324a0f3c5510a9e31e42008f6c831306c4006807d002a062404b8c55112e072e42a81c990f650e20dcc00d197906c60c7807d001a00540d88cbd0366026ca83842a83672d4c69f8c54836358ec21481a9164a2c5459841a9ab92324a0cfcc9503373ebc09084b6831f0dfc057c00d1a2202bc006818f0336043c29f88a10e76026c649419b831e003403e8cfd004222643e7889718a906260068188815f0034688819b001a01f41d3857b0796165c3d88cfd0a7e0f3c01088a11ef2223c44c87310e761a8c87c87cf16a6343c6498897072e0fdc8828dab077e31542a982930e32196c168835b0e0a02bc186419b831e06560068d10831f003403e8015079e2d4c0c4c17b1979043e03e800d19f90426090811f165d040615a81c31011035e899867b03121de205ac2b1077e084c06b40218af2240a006c101031e008405a956b0ae201f400683cb01ee14fc2bc859d111a21fc1e385910212043c97f921b0d9e037408b87310a2a144c20b84d7098211fc23e81950cb2004ca5a81630d3603e4a0a877d0056457453d83090391065690d92ff025617ec0ca84130e4e2492087c10f18510426080818f004202d4ab5857100fa00341e580f70a7e15e42ce88990f9e0e8c29b93bb07ea439c5c8809b17410406010818f29c602d4ab5807d001a0f2c07b853f02ca1d8c0cd8c29020204220cdc571079603dc29f85790b3a22643e7819b07b20d6c0c2892b1111066e45780b9853a2bd205ac57100fa00341e5802101ee14fc2bc859d11321f3c44790f90b2e02d405c869d0f6e44dc09482c120ce0c7c1a2842c817302d400683cb0042063c1e3859708f215c403e80f70a7e15e42ce88990f9e223c87c85a30276561c397836307ea0f641d18293085a202497f834d0e7202e205ac00d0042063c2b894e3079601f407b853f0af2167444c87cf016a061443e418f94a200320c6c01f194d04a61308aba821f2dfc0d98abc82131a0c00f8abc820330a455e801f02120d8c5f140b997b223145d040b58a7e15e42ce88990f9e02d405c8cab03962bea05cd4990d2502d61d183f5041e31c4a4c8ac6809b01f4330402387460fd2006c0b500420134011857100fa02e407b8c9f0af21684446888f10fe21dc080956b001a4bfc90d81170e62144c2af8bad015612343378cd4801b01f40108023009a02d405c80f7193e0404ab585a1111e207444688230582098400686a30d921b0c1e9865b0dc61a6c45685fd17562ffc05582090f9208c403f836f04d207fa006c07d0042008c02680b5017203dc64f81012ad609842d0888f10ee223443f85790ae25294398810f01560ee49d287c9017e020c04092ef022e144c2af84d9091a12243378675250227d45ff885b01820032087c0b501722eb2080c579031903361528bac816b04a405c85710c1214fc2bc859b004201341e3807d016a08ec06686c90d861e2c08082e70b8a1c5c0cd410191221fdc4478877111202f44d2877d02c6196c0cd80a309ba040424540cda9c6182429f85710af2166c44887f7111a20e4a5280cd0022538c1e3892b2946488c089893106b62924123811702b206a403f86de819b1cc406640b5830a0132008c011001e02d408741298172008c304804d004201f42cb81290f6e46ac35194e319b230042b8853f0af2166c44987cb07123352094c5710c1214fc2bc859b111a20e41e385970cce168c23c8731030a033660086091902311c0908972817305ec026c0230b2e060c0108625009a15c403e86610a7e15e42cd888f21f221dc446887f017200842c880cd065604a40c7830b0d9e486c39881b1162202ac152819e836315e44218b0e831f04a42c885710a7e15e42cd88930f96223c43b888d10fe0eec14f86dd0d461e6c398818f162202ac0cfc48d0902157c20b850e831f4dcc58740cd8ae214fc2bc859b111e43e440e888d21e65224629837b06de033489b83e5031e03f457b8bd8831f223487980670ddd033620480fd15ee2e0205cc0210c4a00840c780cd253e02e2066c18f004228ac0668b6f004228ac0c780cd0ae2182429f85790b36224c3e5888f21f22da4335876b033e) (q (ReplayFast.packedGroup 6 0x41ea5180b12a36044c911872b29fe177440d867f0942140c3e182d5020e153414a89b2831355540c486390d5618a2161c04d05be00c415885050b2e044ca8d84c30a9a00bc490872d11c90a56320864500b109163b187610f5908762dc8014814f351475340318562029c11a802d0061074e59b81e9160500c629f8031075e4e9ca1d4031809a51e4122804d03a614142cb829506ca0b44a51811323e602c499880070c5e087426785c70a9a4a8401887db00ee04d424e80ff09f909160e98a2b0585074e02694790596091402685050b2e026c3d689cd06ca0b44a51811323e602c4998800703a618bc3ed821d0b8e4a82165c24505872ce40cd8b70848b0b0c12285730042223c87c8b6903d22c3a161d5f316dd0af68a883e307ce3f52006c48300190ac603e8014853315cc2f3423597c600b4053804d046a551458f8c2f0ae60a645bf82bd0c121a34a50960d079e30c214cd545185e15cc14c8bf105a20d9415888df0a550ac61da895308910a662b98602852b0dacb194235809a08d458f8c29185e15f4afe947916fd029e990802d82f600b40538c00851b1724a04428782f6312a13dc4c7002100b601680a702f6311a022c1fd008a27ca11bc569046d096627895d4805b05ec016423792b21402016c259048a01342cb8237012e00b203cce6b09861f7a016c59508ee1d8c2b7951b078e00b406980d900f100b62ca83c725de006407f95192bd61b0c364821d005a0b2c23c94ff0bb108de3b1823684b3029c0bd827b0b2e0964026427b82f609ec134807d0cc2066c1438573012e320a143c5d119a909ee0bd8cda84df1cec567419d872a0a54b1840a7814e06745f142598e56222c34487b4833b029c55e8259014e0f2c2cb8c2f0ae60e5c13783c70b4611e43db8c29115e46ac35186c9118219b45bf801b0c1200b42bc859f111e226487c87cf033a44141ec871906b653da137c0a7185e0e5c2b98c310af60e9c3de8c2904d3131c02640a7814e09bc1d1804d098e1a546358b912ade215443d826884df029c56380a704de182414d83a3234231c2137c0a707961a84480885510f6213c87c872f18aa09a611884c3189d029e0538259809a08d6911849f2945029e12280a707462bec55585732ad22bd42d1823484831ec4a64423595fa08d455540a784820a6c1d1807d0b2e029c2bc82590ae60e5c64442598b2e029c04b8d37105e168c29f801f1a610916a3c804c8483165c03e80a705360e8c04b91a1033632aa03ec5b900f908fea3b87f7220d08dea0b804c846b1adc29b42318a861682117c15d023a21e40b3825b04b24d2a10cc5bf2645084602884148373084468a418f83721b0c364878b031d079e1d990f321de338c67680bf022e4e543c481e6842f410c8344215823e54fa108c54119dd083ea7f87610d8a1b2c1908329017a13743c7877d092a1402106c779226617e412241ff909a156c81441e7877a1d5a0e7d2f304f5041e1c582d5020d063e0c788ee837316441e0879b09ea1df4ae0818e8367136c11f41b1a2661a0419441a988ea1a9432f82110c99067e0c7877c831b12942914189aaaa18e44c0410f8a9e2a4a06bc7630de21d2c2b2408b868e0cea026c011011602bc026800d00fa165c07b853f05fe035c65e836115d2007c68540d798f2156406b40af815e022e045804d0022003403e8597014e14fc0cf8c930312043c5758cbf06c2007c2d18d0c821f0034026859700fa029c0cf8c930ae6008444c87cf118a32f203cc6db00f20872045c1a900fa005429f804d002200342cb808b021e55ac0d840d798f20634565408b802a1d8cab087a10b3204dc04591331fbe153427b84f30866058c7c68fd723c600f41ff8fb510ca1f1406b936d1fa9035e89991e30bf22a3c10f952707be4ce432980d70d3506a6006819f00fa00540268889197a315429f857919260e4c1d0865d0aa5067e0bd818980fa0054026800d0a7e2d4c649865d2b05043e006804d00fa22240878c55197a34fc5a9410f991a2d346288cb7023a15f41c985b0816b17b431a408b8242047c598404d809a025c03e808b016a03dc29f810f001a06a404581b8824b08dc18940b581160134008800d00fa165c07b8cbd016a50e444c87cf2882049205accbd031232f429f8579016a343c62a8ae9177a23c41b18195854254b20c4c53f0af2049442a887b11e2343a092cd0f15d25264608408b82f60136990808b013600345a98125001a00440269439111a43cca1d83af255202fc44790f90ec60622092c08b024a0042045c08b2641063e390872709d9043e5a480108117022c057c6250021022e008800d00fa022c0cf8661032a01f40068011011619840cf8021111a43cc08780af164a063c59e40af804222348798011001a165ca2080ae833f198432e8021111e43e444690f30ec62d4c05992a9017e0622033c36900cd06266878d0b182207a41668bbc8117003403e818919fa022c0cac5732386417469f8c568117008444690f3011506265158010821f2d446318cba815f318c0598bf8811732f46318b52802306540578189021e0044006807d01ee14fc0cd8c9118f20e9c04592230e562b2c2d0801f11320d6c3e794e12ade2e6a045c08b003e2b2a0cdc53f0af60eb439d819b0aa250d20c7c53f1a7e0d8c00f8a908023063c0c4800d015e) (ReplayFast.packedGroup 6 0xd442dd413d801a006c008860502f604f2094c113006200b42b9801b00222b4c03c801b0a7e560c27d4113806200b400d8011022601e41cd85730ed2006c008800d0af214fc010807d111e224487c87f70ede05ec09e95fd03d2047c261812919e504f601088910fee14fc00d80111626047c2618bb70253021419e82ed02a9044e00d801115f201e42b9801b00220034010807d111e09cc5574031805a006c0088cd7006232141af80790ae6006c00885790a7e008409085e7112208fc5d74031803600b4008803100f316e432340318036335c2b985970af214fc2f38079175d00b600d827b0062044c016801b0022087429f85a1025214fc2d0888d21de006c282817b034d04a644690f300362874656402d803634dc158801b1a66006c239853f0b421414058800d0036004438f81cf02520a940164129801a006c008871f17b5044e00d8cda80fb0ef4109888728ee02ec157824b12c2001c027880d05f501e60c28182809b14142bd800d0566101c1b481bf03f612c4af2402d91261f2c44690f3001a0edc2be801b05660da40df81fd02d218c431e86b080470acc1b49550801b09a400d801108ee0034089804d0b26008c016859702f604a403e80f7162a14fc03c87b3027a09841608dfd20c2207c27584e920a23e6c83585eb05da0bbc42d90491ffa215c0ea81ef03da407483192d71da504f6026817b00fa03dc011802d030a2f9c0338bf280f3013400d801102f601f407b853f022600b458a81290046165c3b086951146098416084c30676168444988990fd61f3c44b8bf717ce563c1df80a3264e058c2a68078825301340bd8113004600b4559889710aa21ec03e943915dd044e0268023003630b4016801b158200440bd8c0506c6007c29f85b9183d008e026817b0036004401185b9287203da011c01b00220134011802d111a226487787cf112e131c3538cd4804701340bd804d005a008c3b4801b002216e433085790a7e083466d4023809a05ec134801b00220c44089804d005a006c29f802319ba076469a40238a7e1d8400d8011009a00b416f859308ee1a540e783e90582130c2d08893112222643f587f70f9e008c65a80852b1e028c0b1810304b213ac0ad905f05d63fc2089c11302f60132089c01b00222b7c094804d005a072c011404d84d2044c0268b6882270ac4026813d02262c7a09ec04d00362dc2089c6a7039223ca026c2b112b6013400d8c30809b044c46690f3111a0134a1c821c82272af40268113025316e4577411380622bd4354821480632bf400dc01b006200b49c7804c80cf15cc2bc8393009a0d8c29f802128ee02ec1f9888f1132040c1bc883521f21f3c178877107b2064432d829304a5006e00d804d059200c200dc07d00621654033839b0ae6013400d87630b2e03dc2bc853f004222344478891113221fc87c87f70f9e1dc43b7865b0e3204a41b1820d07b207340898731027a08dc2b784d709be144c08b87f3061602dca72854c839b2af445782a116fe133ca3b8c0b0206243a094c04d271e006c56d80f70a7e013423b85610986128c65984c7014602ec04281290f91019e026806716de073400d8cd907260d8c1d183d510aa21ec0268231098633d20e6d38f185d019e00d8cd90726165c2be8d3f084e34843398caa80634c8400dc01b0062019a057d21b0d9e172c029831280cf02bc00d94af0162019c0e6823517221bfc594423580ce28ac0588c6a839b02c4638406780ce02be00d938f015d019e00d94af00ce006c018c031015d019e0338661066e02ba033c1cd003615e429f85a1111a43cc11a95fd161e28740338ba0846b14fc2d0888d21e62dbc2bc801b143a019c65541cd803628ac0e6866116d215f490d89870e621c2c65341cd8a7e16845158b690af2006c446835121e6019a059d64f037e0cfa018c3bb122a1b3c2e58ae70399006e312817b003500a62dc86608037006c11a803118e215cc56387491651006e014801b0cc215e4057876301660e6ca3b80bb2272196c17040b38036198429f8afb0b4222348798b6f119a30ba014c0af14561d8c014835901660d4c33883658a7e0872059c573015e2af454b80b304390d662b980af15ea30a45b4883b282e4c7a014c031015e28ac6988afb16de2f64617857d054a0ccc04284c300510d5656b801486a72c3c22d8b7e85c316441704351911a43cca358ca6868b18841aa433d8a7e1b442bc853d0b3504d60368134816b02d466d420d86c60e8c1f9418f831e083205ac5050801014e02980b48677164c4d44331846a2f82018c2df00610cae26d83dc860316dc89941cd855a073214ec549104105de14e8176816b0e2c433403b807602d214cc57905310ad68798ced082e1434180866080532d2c6278cf119ea0e6401441a796e2069c5ad41e7856a079a190c3ef0742599a18fcb432bfa2d1a09dc0b102762e3c5c985730f790c462dc80f683d32db40f48b72861b104c27e430b89fe140c26f84110fe50a6629e8298861333240f48cc485ff0a5c49742fb880607acabb42e787d6058a16ac6fb0e0644ca166c73114b90b2e3d49266858701cc9b041138b2a24a4a1841078ef21bdc3be40b1809a131c02685970586060c16f803106b2165c16182df0062060c1db824507ca0f9c08387ad294602c4a8d85910d9e575426f8d5f0055))) (q (ReplayFast.packedGroup 6 0x23ec29c81630f3a13cc94e80bd0c3a263c0ad41dd825a0e04106809321a6073c899817b0ac60db429a847f0df61bcc0ee82f3031507760969133041a024c37986fb0702434c0e7817b0ac60db404484db0b1e4bfc8878538825b136c0bd820d00ce132c1ed84a502f6136c106806709960f6c23f8119095204b43d883c708f2175c97783f112fe0444186412d82f60e0426d820d00ce132c1ed84a926020db4253847f073a163c282942d2102424c7b8861100c6108c438881903ba0a34ad9852f0a7213cc096815b20ee1e8c94e84371e7a4234071870120910776849815b010a3b7c969902100de07940ee8925279e1c121edc58f10590cc6198829b04d10f563a69252808b011482043d3874a482ca1d43cf8a1641fa1dec5ff0ef90eee1d388f486bb08bc0ff42f184de05a41788b15049502d620080b5199505ae2c183b3114a05aa0ffc11d129a07fc1ae436782f60aba159c2b3057e0604105836687733c6479c814f1e81029e1dc80a702a2053c74543b99d463f2c0a68f88864f047c0908b3684170f9c049402d805a03ee2c181c8805b0d7c08e820d234e1c2c3fe87310fee00b4a86801f09b6201c0ad402d8e16007c162811d07560d7c8d387fd107a0c9c0d787fb0416024c01691330ef21a1415f80a58756057416281c9042a1c843ae8399014a1fc403e8207076e03ea105c53b058a04741d5835f234e1ff441e8327035e1d841f383e107ca1ea41dd820b02060ee40e781fd03f623dc3c243bb80fe07ec0e783b9839207a4ad283b1ab8a01f21d6c1cd02d24dcc0e5421d853e0a5c10e43a3853e0cca1cec27306c60e261308381800608320dcc3c71285000618e8709101e1cfc00088d71032477a006c00d03710dfe00688fe86f70034a394379801a1cd20b6c00d02d9024e006809286eb00343dd4371801a53a21b7c00d2c0d0dae00694be86cf003455c4365801a2dea1acc00d16350d4e0068c2486a3003452d433f801a34aa19ec00d1a0d0cee0068d04866f00345134321801a151218fc00d17d90c460068c38861f0034647430b801a321a184c00d18f90bf60068ca085f7003465242f1801a2f02176c00d19850b9e0068d1885c300345a742c9801a2c9a158c00d16810abe0068b62853300346684287801a32e213dc00d196109ce0068cce84df00345c64269801a310a130c00d18c909660068c68849700345cf423f801a2f3a11bc00d161508d60068bba846300345d4421d801a2f2a10ac00d179908360068af083df00345fe41e9801a34920ecc00d16c907560068cd283a700345b341cd801a34220e5c00d1a5d07260068d2c833700345794195801a309a0b4c00d17a1056e0068cee82ab0034626402586c204741d2829b018a009209ec6872cdd04ee2f784b52c9d04e63a3918882531d943b38058822740fc81c84372075033614989b1044a089c791404d809a033466a40f5801a47a2063d3e9073902ee0068cb115c60a6c60440b78346098c12540b1801a542203ec00d184501e61c98320805b00340164067801a121a026c2a705422f4a018c3a707d900b6869809280070034001402984de2bf200fc00d01e9006e2c08792802300348d1891b19a5003600d8011098e006c0088365009a00c4014802d00360044006806702720e9c2bd801f027614a41154067809a00c4014802d003e02c400d8011001a182438f819b030a30ec1878c3e809b00a400f80b100f22a7c3048067009901e600f80b1158a00a4018802d0036004400682a3122204e456440318036004410e802d02f600c40cd857b005a007c058801b002200346228c3500ce2e1cafe81391891019e0c2802c809b066c5614031805a007c058801b050d00b6014801b00220874058801f12b62ca2014c01f0162006c639402188ee4a0a00fc01b0022131c00d80110b7200841b180150af214fc01483a707e600b4698853f00420d8c00f8afa805b006c008800d0272294401040298a7e15e40108363003600a40168af91a6a019c478819517ad00b629f802106c6006c00f8aff0ae6019c1ba8aae805300841b180290a7e00b400d801102720032016c01b16da007c54d40299a82008613480210a7e0ac2010c01b00220874018800d00360044014802d07360084063865b0c0a15ec2b9859d111e43e444690f3162a1f1c0bd81d2806300b41cd8021001a006c0088029018e196c302857b0ae61674446801b0022003402683cf00620052026c68f2bfa05ec5b4402d803600441b2802d003600442dc802902f6008400a895b162a2ce2016c01b002216e40164031a1de43cc6718ced26de512405f81170d461cc447685e302ea2724173402d805205ec010801512b62dbc00680210052168444690ef003600440bd8015016201f40e7804c805309a4016876900360044018853f005100c600d802d0ed20e6c01085730af60044006859d018e223c32d90f900f202dc2dc8030816f00842bd802d0ed2003400d80110736031c32d85730b3a01e4446887f162a0f3c05d8477098600bc06e859325fe23b4aea82fd022e135c28884170982100c207953d016e17ec63b8c7f05322e5a05dc31f160901e610980bb055a093a018c309174d00b666c801b0022003409c9320804309a4016801b002200c4089812900f20e6c2b9801b0af2008444790f90ede1dc432d813d2bfa) (q (ReplayFast.packedGroup 6 0x48c7f9860d064a1c2401341fda332048c7f981411fd62a9415d8fef06ae01c42568ffb253a0c9479085471ffa505c17e833b0de212147fa86f706d21ed20a0c1231fe607f47f682bb02823fba0fec1bb1f660d6c091832100de07f20a0c35b024601c41908fb322b618b40fe41238b520cfc75681f9067e3ab42378feb02463e3c0a08fb300da0c1a091c33f1d5a11bc2a6858b0a0a0c5c7f78aa503ca0d742758fe71f6612a4253831b1eaa3fdc132812286bb0cfc756846f0fbd0cfe23485a9066309bc10643178b520c5a196c4ad1fed009e3f18026862f0c5c194c6fd1ff90c5e22c8ffd09aa11dc18b4321a4ae282a18bcaa50a2e4942188c699062241e42869086862314241e742e785ce074c1fe8194861f10cc190430d88661082185c433238100c62218030860b111401842f3888200c2178c54100610bb621f803085ab10f401842cf887600c2163c43900610aee21b8030845f10d40184211883200c20e8c4470061048e30c8122825b0184096413d857604f20dec863070105ae028841509de245a09cc3a9045d048e03493c9037902162fa821080af0dc4820402599aa00946988057072e1d6c1b088c5084e34f4426884f0a9e346c41c90f92afe1c640428c6b02721dcca828c28810b25740f4405799aa0094698839700ad00960b28025010a34cc9c8880111e607442ee90a2810b00944c981e8804b33546358393010a00946999137185207fc4578af4804b2bd46358cd506c2048c68d81e90b0a160c38587310ec2136c012856f094a14ba042c1e90f3e015a012c36103d2047429d85ab0a9600c4042816b1a6626240128c2880af015c69940e19ed2038479a42b184260edc1c8426f810a00c2120cfcd2106051c76d40a784de090405342a180d24f2213fc047044d0626018852f22460622137c0a71a96050c0a38e9284b31c84a48424b934e05445434241828205240a28e96844f48a41de84148403001c8b1849122d9079e03884a515ae10c20eac085099600c20cdc7d903363c941128f3e8337088c113900682e30bf41af8260803f007c120416f8e1200ea0adc189006104e616283a506c60e4c1ae410589b64aea07ec3a707ea213487783630796160c69f94490b62045c398896701ed00c6018817d02b500c607e8b4b02b606040188cb281fb13140ad403195ca00c40828ce0806333840ad83a5005e04e4678895519ea20dc67b95c5181600c4b288bb48063160c15383a5072a19bc4c5803121ee22fc42780bf0d46207442e820701f904e60ad813907a233da09ccce102b6160c09c8cf523462ed41ca8a1f0f2621340f38c0a8273531c4128bb52ca2302a082c15b191604146058139054e0a846788bb51462468c67b8d6119e904e60ad83a5005a33dc518898919e2255467a410599160a6c20e40f598c611dc1aa40e382360b1c08284d90f7102961f2903e805b160c1964011841a0cfc0528011005901e67ae816f1f7100b61398173030607a4ab5819a8023004419f80a5005a07a403c824b01ea000c071954902720a84158817103a904e611b809505e1038e13482a104dd01e60c180792b4e000c1984079ab4e0b7c1b6891b073a025407b801f0ea63dbc4718fd302420bf2008c33f014a00b40f480bf01c61a2c3be8079000609640c182930d161df405f82010e4a04e4008425985260cc4164820193b2084c1e188f90c02212a03cc07902e7000c13040798306246c03c810302e6066e17e809501ee007c4c24173933e060c008c0bf0402004203cc68b0efa1c6403c830902e2004203cc07905f9038e19f80a501c60b540f440e3830607a4ab5809501ee1d84001819b01ca038c1ce801f0ea60db479d8edd0082026412581211fa605ccb3895b084970c24150824a8337000c00f839d0ea60db4823411582f60b22052c367005b07a41679173067e58ec08a802d2a8a0834b1f91330ef2196c34280a5061e0c7c188824b04f2082414b80ab073224ea052c2bf04c2160c8d387fd107a1fec08e83b30efe0b141af951d01490456b1d963f039e44cc33d82b7076e551419486bb04fe070c31f8289022a2652016ca2b05f6066c001802d04b10b3e0b2818303d21ea419f427b80e647ea049c3e5012509c61c58710849b0da4a264201812a0c5c1768b150611077669990a3194d0746699944916d1064696e821483170e6c3b885750675033606692cc82e32c5404a80f682ab3cdc78e81471cd104b630992d2803b00747c381491f29049e100820504e20742089cfc520c2050c7cd40018c2e0002083c63f135d04067ef88e71f5102f67d381431fa902ee1b083630621025626d812d0a6a11fc0ee82f3012a04440ba818b07e20ddc9cc84f7020d025617981dd02f60e04096856306da14d423f80890ec2046426d85b9073a08342c781630f3a1c6405e87750202049c04a8d2711f614e499384f329ae18741c393990e0609340c880bb022609cc09cc29b00f902ee0aa827b061602ec4bc4101825a1e7408c80bd02f608342c7813902020dfa04ac12d0f3a058c29a847f0ac61d8408c8381012a049e0938171060a1acc1674095825a1e740b18119017a0bcc0ee817b0702158c1b6808909b6163c29c932723d618741c29399012a1c0c0e781fc85e705ec1c0812d0ac60db429a847f0112046426d839d0b1e03640b781751a4e) (ReplayFast.packedGroup 6 0x42ca01ec00903c607e42fb85f10b8200f47578ebd1dde0b7c3e940498c861914048403d83c607e43218645045e00f40918ebf0b52024201ec03d001207e42fb85f10c86191440180491d663ac42d48aa903d2153436b8ad7094e3ad2024c00903f217c432186450bb6500c3e9935f043e015477d8e6d00920246048854c809301242c3809909d5048e32281f9001208bc01e88570c321d7c0348233237e0aa428281230a9a161c1598e851aaa12a427542b3896a129c69d84ea82470acc73f403d8012078c0fc85f70be217cc322830d007a048c1658ef31d823c0c3ea867923ae200c7438857046612d4784430d9d2a3a3c7468e9900d200fc3ea8679100639c442b8233096a3a6a091c1230012078c0fc85f70be217047578ebd1dde4f8416fc80310ae22d412e8ef1096a39f40da875f062a185c77a91e71ded097636b864b04ba184c3574123807a00240f181f90bee176c091840510b6219442b87c527c23aac03486190ebe08cc73984b51d69048e322822f0c86120c26a812303f217dc2d48eb08247120c321864509aa08bc00481e303f217dc2f893e11006215c2d4821d1d7e0894034823302460ace25a8efc855301a49f241e18dae0aa2004c1f503f217d43218645056612bc00481ef07ca0c2a004c6450bea17dc0fc81f5056612bc2d4800903c2414a159c5f703ea078c0fc85f50c8a0acc2d480091d96413416382df095a414a159c2b30c860c261f2816c8567190c159830886170df43db42b38b5217dc0fa81f90c86191400482b3061308341be8066824739fc75f8eb12c6e3baa05cc12315b602e455e42df85160024765894b04de2af210ec21d1dde08bc77d42cba0120b1c75b42b38b5a418203ac07503f506f639581bc84d344dc600423599aa2eb43378cbc84433c1c85d82c72149087601882c7215d07361638ede82b30bc4137815882bb156c2ae413fa26608740c1805980fa01641599133027e0abc3d09385039104fe89987a103d20e040e7820d07ca0984157815d06ea08541528399004e05c46f39041019a19bc114822102c23e5417188410fe21f9c3fd943b002a04fc2dc81cc827f33b409f80f0843b1ea40c14059830601f43be86c70ec20acc1db82b10e1e358c201945900b1082e04a82ae83fb0afc10541efa0a2416c1638ed283c33b2c163904c832308d487c8190817702ec184835f04d100e62f0803927e9076607f95e6834b0584053419b9e020bcc774416f9dfe3c041678ef682d708fc14b8353059607649c281ca828306fc0794123915e300414f8cd4816302c40f4829f03dd03ce0f4821d054a0d92004c00900bb0bc400a400980ba129409184ad0062078c0048141099a0cc2004c4af0516187c37e8009089e125c7af904f01e640620a0c44f20a1048e6a38ad681e7099403e405d80ba0b541178ec701e61bcc9ea849b12a24192079c05d05aa08bc7638319004e3b3412982d5045e3b1c18c8e67045217d43758ecf0c22048c89186491da218842838ebb033201a4079405d9d9200c482585f506320174315912304a6066c091c4cd04290176018904b0bea009c82c81230de64f540288f9720b619242e3805d02de415a091c03120960c64129819b20b616b410a405d89364ada013c1411d5a01747d98027028e3fc202ec1411d5a009c7f881511fd601740a08ead03fa3fbc0b58fed034a3fcc0138ff10a0a141c7fd861d23923fe493288611192048c09b87550e0e4acc16f817b1a2d01760fe8fef034a3fcc0f18fe70c320504756805d004e3fc40b58fed03c200c20fec0271fe20504756816b1fda00c40d284551fe505ae0d28ff302823ab40138ff10bea07f416a8fef095605ac18541fd834a11847f941a582823ab40138ff103fa3fb418681a523610c363188141004e3ab47f881d108e2181c19641fd82823ab40138ff103fa13e4185c14d1f1d07f67fc85df03fa3fbc0a08ead004e3fc422581d083fb050475680271fe2074402e860b03fa46e20f0c30d10da221418741418616009c7f8846d08ae3fbc0f08feb029e3e3c0a085070a120c5c7fd92051f6505060138ff1061611b47f984631fda115c7f7860b23620c2c2368ff308ae3fbc3058141114d0c5e0138ff10a0a142418b41e1861611b47f984631fda115c7f781e124863f9a18bd4151f65048e0138ff10a0e14240918ffa8617009c7f8830b1fde0b3c7f9822f1fda119c26380271fe20c2c7f782cf1fe60c5c0fc8fea862f009c7f8830b1fde0b3c7f9822f1fda17d48918ffb03ca3f9c18e9261004e3fc41858fef059e3fcc1178fed0bea448c7fd850703ca3f9c150c61905410c2e252830b154a009c7f884c503ce3fb41798ff315ae11720f3c04703cd0c2e0388aa5062e10c4a0b830b1fe60ca426a430b80e2009c1858ff0862f01c40138ff10c3e3fcc185c2f3254e3fb20f3c4150b7a079a091c3411f65009e013846b1d5a114c7f7845f1fda048c7f9830b004e11ac75681231fe6117c3918fec8617182c9bc430787ca1eda0fed1f5114d06ee305830a828346fc185402782463fcc55280271d5a0bb41828fef1fda139c255934c804f05047f5802703c23f9a013c1231fe646640138fb30a3e3fbc15d81bb1fd9009e0fe8fed09e63fe49e791990a0a05047f58123154a151c27380271ff6146c2b78091094e025496f8704804f)))) (q (q (ReplayFast.packedGroup 6 0x8340588251002a025c2ca92ef022e0e7403383d9039e21443fb815900c6196c3be819f0e421c9c23e86c309a6576490240638072083405881e9030a09cc1ce83d910a61f2c04b8067039e4bbc16086dd07f21a8c31892052949018679681611f2900e60bd803880ab0a7c03e403980720722024c4cb04de46da01cc273070209841a88315009201f404a8185042a08241d3820d05363d8c42780f701c615fc42987eb103a21344118393073a0dfc263833b0156031c0ce86750cca064c50883bb0d5a1ccc4a0884710220154060803880ab099c074808125a10126106883306fd00fe35a84d48073030c3e04035830a08c2019c4912405002e22b907d08da422c305846320ea11ac842800b006614142848fcf245a50647d1403388ae41f423681bb2115002e43491310071002613783328003190c0248001030205b2000c1230c8a00bc02485f70bea17c42f98001214a437c809803f0016200c42b80091f0212bc25a82212176436c0fb81e520ce4d948194009a14a00248338033044242ec0f290330c321d7a019c4ad094a436c096903303ca01ec78380310a2e431a004c1f703be088481984ad025a436a000c123009200242fb85f50be217cc32186450b7a00d4000803300aa018416f905b03de200c03181e510ae46fc80e91df04b641b2030c6430092048c1ce85f10be616f432285f50bee002401a80010122015401986430092048c1ce85f10be616f432285f50bee002401a800103ca027c03480610fa619e44018857036a477c18a90c1092e52d204fc1f5046501a6805822f060d015601986430092048c1ce84c50b7a19142f985f10bea17dc00480350002032404f8d0b090a01544018857116a01a425a819703ca44b4795825d1e8d065e3228049006a16f432185f30be217d42fb800902460004048839c80ab01543e982c71eae3c9c8968eb8813f191402480350b7a190c2f985f10bea17dc004812300020e74262803301921b5c04f881122be1f4c7ab84b5202903262fb85f5004e3d940f7912d0dea08a4799409f8066190c0248123073a13142de86450be617c42fa85f7001200d400086d700d212d40649015225a1bd41148f4680d301242fb86451eee3d5c16387d31d12200c0f291bf1eb601a48ef825b1f0900ce321804902460e742de86450be617c42fa85f7001200d400085db2152414480182eb044a065c01988030dae215c853809f096a3dca04fd09b20a21ddc24b866104221d7c81181e5012100ce09180490bea17cc85485f720060bac82880090c8631ac51e804d15e9000625784ad0002079403d809f1dd241448018f73214e0394019825f03c1027e25284ad005e027c0db86d71e1600c428b90c8836f3b4c018906122b605147e2409f892e07a2000c1fb0516027c22e8505055200047f4901d206e40d417582250dae2df44658c6a80030c2c0008613025a0acc0db88b7063a3e12000d06921c640547c18001036a439418d88b71fc90c2e408881322be4abc16f87d304ba405216fc0272b9641aa154d02320a23dcc853825d117a04b201ac123009200242fb85f50be6190c32281f703be00d477490a92046400c019800b1006215c8df926f2156096c84d84af095a22dc15990a684b716f42e0926124b60aa201ac16d0bea00d404840c9a17a0b1c785403582da17cc2fb85f5095e12b406480350062096c2d490c884b712bc2f9816d0bee17d418582df04b50c2e2d48f7a85bf04b416f83078b52403216fc81122be002c2d490ca81933a240648ec28567184c09693451ea5048e3228643005e012400485f70bea17c483b9091056641240fb816d1dbe00c409142b3a0021f4c40188b50566079476f82c70062420484484a50a2e01ea159d02104ba424c25684b5056501262d686430c8a135402485f50be217cc23b84a302c2140a114c48504522ef2165d05120b608bc83042b3a102408480086791ee1024604c809084b73b0c8118031046716a481541f5845e409a048c5a90121048e2d4908881933b7c7858f0d1dd23ae4096803f0b69026604c82d50062426a04ccef7045e3ba2048c33505a6016e16390b4807b40e481d822f207900262f8864303f2002402d8091007a039404c8f06807b024402d803d0012078c2f884ad0192097c12d902e819300f425781e303ea12b41458abc8123190c06480990121032632180990192016c091803d0012078c0fc85f71d863ae43e9880310ae04b42568f0a8193048c2fb86450062403402d80090c8a048c01881e301ca40ac01e82250192087625690c880b7048c01e84af0c86191410e803100b602647bd405b8c8a190c01e8233043a00240f188d1095e17dc2ed80990b5215347ab8f5b1ea61474112805b1f0908ce25785f101323e0210ec123007a12bc00481e303f217dc2f88e751ce63a0c3e98803116a12b412e8e84824717d42f88643013242943218009007a12bc04c85f503f23ba409180e51ee5048e32185f5001200f404c8af50dae263204cc3e50b5a0c2a01ec03d0b5a17c42f9877d0c860c1c01ec64302da00f40fc85f51dd2426c32282d50bea00f41694055a0161f4c85d403d807a190c02a80918b5205b202ac03d0b4e012201ec645007a0b1c018800903c607e42fb85f10b82087481290050fa6200c42b93c1216242d425a8f75036a1d7c18a861723ce) (q (ReplayFast.packedGroup 6 0xa740bd83b502c2136c47d88cf2b520d1c3a6896102520e42003d5a100e6001ca0b407386d21a7c0fd80010c4204a4a0b406b830209bc03584cb02d901ae1378059030201fc01b81fd07ca132c0f4805f02c2272403286b902620394152829f13960d941f583710d3a360c065405f80fe01aa02cc18100fe07f41378059099605b41f2805f02c201ae7358151007d017e0c0826f000600dc14e4059830209bc001803702f60164032963509c6017a032c26f00fe029c030c4cb06110166137817b11b223ea01fc07f05f203941244037806e06043b4803f008b1db40b6403f82da1b4c00840378ec205ec3d5803701a600fc12a83b7027e1dd402286910562084c06d80d501da098c16d873d0806070c14440458f560e040e7817b007e095409f877501a600dc3d481e90f420f940228115046e0a940688027208a0bbc7ca8111021607aa022c7ab0f5207a41c087a102f6034405680d30f560e041f2817b007e095409f865b006e1e8402c806b010e0184236804480c301fc05f81bf06ea03eca1e405982f61eac01f80d307ca0e040e780370f521d8476281fb04fa26841a182bd0d3e070c13a814708d240f201fc0d3006e1eac3d481e907021e840bd803f0eea016403081cf055e57140b483e501a203348f8806b00e901863d587a903d205ec3d080370702034c01f87752bb601cc02c829f0ec2034415e84a9096a085c35481d3023e0d5201fc77d019201840bd87ab07021ea41f28681006e1a54069803f02c647c48f18074807f1d8425984a928a615bc90184eb09ba0a5401f406182f61eac3d083810f5207a406880370d2a319c99f80d30ec201ac06f91f1016e023c04e816303e2075c56b83550206497402a83e500c2029480b8fb9030e0194306837b023e046c96882e1102202a424940c987ca05ec01b8c67267e1eac3d481e907021e843b080c923de0c0c0688163096612a42578ad706aa15bc275925d09ba1d3c18840c98b720322069c7ab03f900de3d587a902f600dc02c81e907021e8415780c502f60a7c1f383e501a23d7201bc7ab06ce00dc34887a10f5603740bd83810f5207a406880e901a6031406c40e987ce0f947ae40d98f421eac3b080d881a71eac3d481e9006e1a44ae280d281bb1eac3d481e9053e034a06cc19510de123c15887d700560b6c20140d38f5601f41db886f091e1f5c10984032c9600ae3c881c1005500de3d587a903d200dc056c2a5042900de3d58381039e196c3d481e90f4205ec0fe8027019216e406880d307ca4da41778061014600dc17c945308d64f3c22b846d207a40e481d80a50c1602b2069c7ab071103460b881c9055e4e141d840c98f560d9c3d587a10f52031e0f4801503925724ae282fd270a01f2061d0cb217e0b3c86b40b183a200c4850409f83363bfa04bc091068a1922048c0012245022e1d594268013025c266820d098e132c137816501220afc04f80b106d201f4ad080c50dfa1bdc3d4869f0406458c0e281c70012576c7408e7b057639f421889cb013e132c266820d098e09bc045809701220594058807d018a0afcad086f706d21bf410181c50f520024aed8e830dda3a14325869f22c639ec74085e10c0e39dc0e380c3027a1734383848511760cdc4584009899a0834263808b02ca132c1d6858304f200243fd8297032205aa061c20d018a059473285552bb60eb2058c4cd07020984266820d099609bc1c0809700fa1b4c008839b0eb605c417e80c5023a0b14061825705ed027e266820d01220afc04b84cb02ca295404f807d018a031c058875b0736034406980c3023a25f47a640b1899a083415f84cb04de131c04586d300220ed43b683690dee1ea4064833d039602c411f40d3899a0bf4068c39b0ed2133410682bf098e022c26583b50eda0da437b80c9075a09e417f81910ff5032612782530dce0e2c0eb91bb069d031e266838881870b141af8138813f133404b84c70996028c694929d00da01bc038807d0122025c266820d099609bc045816506de031407585550fce43cc17381670b16047417d83b506d20f544eb40978122027c04b40b18156155204fc2b70d82132cad081bf06d2357c16e409781220edc15b86c1099a131c26586d300221da46af8087012e0f9406186f30162027cb11838f2281030e15b86c10f7e1b1c0f1810705161d9426e83cc813f133426383810da60044048826109961b0415b8d5f010e1da4379809f01630edc2e58289132a4f349ee85fd0835027e26686d30022196c10684c70122025c1f284cb0d820adc6af8087076e1da4045826f03860e0c9ee87510ed23bdc0c58f0f03920ad446f40978996024436082b71abe021c266820d098e0e0413792670dfa00bc08681712c461a7c76b8edb0576458c76a4091899a45ca045c4cd145645ca031c359006a0c7a024d08d20ee0aec8404039a102073483b403582f600d40df8655007200d40df8125041a025c1df8067039e012403180dd25de0c8c02094a5037e0efc97782910682022c1be812680c70344a68404980721b3c01ac063006a00e4977812b037250b41a0834d0996057c16e40358072018cab5807d041a012414c8091050e4dcc01a4091898e018a024c063073a083403e829b017e0122031c27300c602fc06c80d302ea0834058839d00d3058c05187ec80c700e40c282c104e6) (ReplayFast.packedGroup 6 0xa6001800b06da22244c491a302fa03dc09b875300460ab400fc753026e007c7e9904702120a9c193401f826e02d40ee9413054e3ee2008c0030b52000c00f813b00160db4444871f131205f400c80110f221f8430e87512b6609649ea877c804f567c001401981ee04dc3a983108023000c00884c90031008e01481ab1fa500861568202803f12bc25682ad051500664a88226802f16a4001401188e2056a006c4c50005002e0c0800380060832004c0010c91001e8e5800f25f9000e00382af02f6000a003c009000d000e0c1839d000e1b4c01a80110ed2000c1b68095003e002c006854d04de3b646c9945f24ae011c281828d22ba06e2005c4cb000f001c8b9800704e6001c0058066802709bc078400b802e05cc00180070032008c0f484bd10a61f2c3f5884f103a00d4001800706da00840f482a70026002c00a82fd0242261452694e30e6206bc10a94a5025e083c19d4023800e060a00bc007030600d40018007002607a400c84bd02e6008c00b803706da0dac1c9884f054e51dc16081cf004e008403e95851f2a379c6f28079202e0b8c14240178016005409081170006001c00c818303d212f442690ef054e004c0058015002e4bbc05f8068804707a40018007003212f442987eb109a43bc009800b002a008c08b812100c6058c0c180a3002e545cb0d40238676001c01180350305008e0018007003205cc03e81e9097a21340d4884f0016005407188530f961fac153801302c6028c3f680f10182020c17e8985149a1cdc13282f50cd21b7200cc0bb06c600d41644013800e060c009802125de042c08881da802f00d40b281e905f608e497f80628027002c01a80f92a32004c00c8017022e000c00380bb020600540b0836d008a054c0ab803f0526008c13940458006001c01a80bb03d21fdc42884bd04e500de00380668047000c05d836d05fa098407085071309001e00383668017002c105402182da1ed401b87ac801705940c18007804605b41f281e9000601ac003803702f609143d6804b02e20bf408e804f0016011410a82a51d8a0af40ec95e70042549a022c0450625002e035804b000605c417e811d009e000c0b8803702da1eb412283e503d2001c367921b001601547518fd10db21b5c7e68fcf08da18aa02ac06b02f60b0c4f4400b82da0f94001806b000e00dc0bd8ec505d20af40369219141e023415884c30d3a0dc4005404f82da0f940f4807d053e031415e88eb1eb9012e011803702da1eb41f281e9000e1bc4351804b00fa0a7c062804f11fa06bc13588290f9a03ba027c3af018a07a414f81170b9d012e01b846502d9011608c800702f6245413b80db0656021c751402383d2000c01b817b0cc2047c0118137008a031c0b882bd053e02bc03e4045826e198408f81e9000605c405682bc804705b41f2806b000e00dc022804b009e008c126938b04e20b649678936809700dc330858103d204ec03e800707450116025817b096201b4046813505ae50640b683e507c2000c0358007006e1eb4022804f037e23543a18295051e26da027c6610b0203cc199807c808b05ec0259419006e19840f48007027601f414f94db0089012e01b866103d2000c035800700ae012c0b8813b009e238c03e829f018a39da027c11f03d20154750404b80ae00dc0b683e5000601ac003804f009605c2027c661023e03cc75088e31cee031403e404b837e013c10181fb00964e0a02bc0370cc2047c0b683e5000601ac003817b1d4604dc2588057037e04ec9c6405783d201547624045818a2384a444007830207f4003817b00be04dc039804500fe029c0b0805700b1017e0228181000e09bc03f817b06d201840a8814b00ae058403286b901ca01d47a5405782a2015c022807f00be092c0738f1e80c30da402c805f06d20164022800704de01fc0bd81610d720394030807591c604ec04040619ed605347a4405f808a001c0bd805f04f6058a02cc057008a01fc15e81a501ce055202bc0450302001c03f817b022e05141bc814706d207f40d294cb207901160c08007006e19840bd8045023e0aba022c17b000e01d40308059030201fc1b4806b070201140b191fb00ee013a022c06103020da402c800704de01fc01b817b02c2011423484cb0282080a022c381008a0da4258826f00fe023c0a584cb09861a7402b408f86d23654234869f040606b40df82190691020625884c323dd01d60c081fd00c2060402c81d506d209bc03f80750282211203ac08104de117c22984691f763ef49228fc080c3060402c826f00c2132c05681e880c305ec0c08007000604dc1bc8171057901660c0826f00c20162039c26f09960604049405985720604003826f00fe00dc0bd845f08a611a42658205040605b40f487ad0342016403980b300fa0a7c81f9039065e40ea039c379026e3f347dc86d901ca3f4425a8f4e80b3060413784cb02da091401b87ad03d20e040a5814502e20ae40d089510166071403e829f00b2042c0d1834b1186134a02cc1631f0e08f41a4400780b2001a035c18103f901662a4826e800f060400181fd04de01ac02c807f006e05ec1b4800700e601d402781bf1355013e0fd8203009e4e0a03ac36903fa09bc03f80650d7204c4073807523e247bc0df956c80eb132c1b8869d077101ce02c806b04de06040fe8003006e))) (q (ReplayFast.packedGroup 6 0x336cae28c010076004e01f80190006002c5d680ab009a336c00987e721e601d401a80f680771d84005801100623204ae485dd01ed00de0018d112b8a3042011c26f01dd000e001800b15b5005e8d4802901ad000e0158a9700462bf400b8003158e177404d8aef2b922b3a011c019002e0f2c0de8ac700462a5c02a8057157a02e40ff8ace8047008c00bc01915f60e5c57a800d15d2350c47487cf0056561c20f8a97159e2af44c5801680070e4c0014031a2160042013c0392351007e00f84db006e00e401880270b920c044ba4035806e16ca019c03700c100c601c81b0804f00dc0d94023807208ea00bc13b155500260048b44802b045c0208000801f02ac151956f10a61fac01f801280132dbca638b52800300040078009000e00540f981ed0046005c089805d095a01c494e8031004e3d0c0a18f1a80631fa47d64027804e14648af88a90062429c17990c88063181c36c85ae804f400c179900c8047010c2ab801700b90056000800f0012001c00a80430aae01240a480170075005600380170202052405e4001802e00240fc8015000e00040804015801207e40f881f70086155c96d81e5001e0024003801705960054000c1490001005685a8059201a40ac7bd96370cf2087c1118073007a3d0a007c01700124f3c023800708a20234037800d00da4bf48b18415002a0bc409085ff218e42d4815900d24c2030c408915f03324f847a181611f51002600b800900d600bc003803509f2014400782f1028e008c0b78045031a48ca007c06b00323bfc86182ed04de42d457a93ff000a1b5410e40098032002420b805b006a13e4013802305e2019c04890cc8013001c004800f028e3bda007c031001e45ec252861a801342d400c800880630064018800900b500c600692fc800f003401f8077000e3f846e082f3059e07447eb8fdb03ce3aa2003c00708da119c7eb801f002e3f7c11780331fb5001e00b803f1d5237047ef803105aa3f5c7ed85c3000d01de00b8fde80673f7c019855708a2010c7eb8f8d05e63f840fc814f1fa900ce6e08fdf1d5200c40e88fd71fc200cc01a40678a1a141c7ef404b818a09a201ec49f1a51008e07b804b0cc1007601090488013187c0044001801a007405382f1007a09040428001028e00c47e3400180323a8c6a485c301ee008c000809700c900f616781d105e63b5c6a4807f1da9007600e806d05e21984006827e803b00740a180211fa9007601e822f05e6019c038929d24ae3e8478b84ad03ca12bc0fb8fa51f263d2403b801c80cf0084840403d85e23f1c0a18f9d0086495c96d807100de3d9c033906f203e07dc30c803d05421d7a01dc03b216901b601b806c80d3007c2b74065a826244a031c3a50f01017601d90b500d2426a01dc06500c6427a002c0050076005c01090bb05aa431a019c03301090016002803b80423c1a002c021000a00c400b90c6800b0034002803b1c86386c2fa82428077001403c96210076458c25784ad00f6001c03f805c80f30084852405da01e3df4867902d21a23eac096889b27c1001603c8ee71aa60014781803b803e12948c1400580fa3bec6a9803b000a063402e403b8e1200346a991631d6600ec74c807f803e1294901407d80523c1a03cc01703a2008486340778c26459203accdb0f8e2d12039d0bb214a08bc863406b813e02c48618305213d016e04c909f00b63bfa033c06700d501b6022817880cf019c841822f20e5019e20b82bb00cd01ae83d906f05e641e2034c2f3216d019e83882cf20dd019615d822f2185018e16790a080c30114082400381fa000a02fc5d500050166169800280af20dc00140559312000a029c9670005013e43180028097560400140458b0a000a020c54b000500e63cf8002805705f4001402382fe000a010c5ad0005007e2d280028023004400cc4cd0005004600180110386070415681bf0f22002c109817d11120db400c8021004615a42b583910506028427180ff09ca1d6400f4023800605f400582ad003200440df81c10f22008c3a985470006004400c81bf02fa002c3c882ad0382070c01196150ea61614ad9802b0a624794099402b803200440df875300160db43c8852d0aae0112011c00306da222401181372292161401b852f0aae16b44da40238006007c2c28d668043000c00c8011037e002c1b6888903860704109817d070a0e341a18021101a21bc015402180060ab40be816304c60b6c3a88967003f03dc00f80228033000c00881bf02fa1d8c1e283132a760d0c90d80530d9e1e648a385ab0081004600180390276002c1b680190042000400b801102fa11540228461026e161426d852f2402125a01cc0030016006400b813b11120db4025802100020ab40fd817d008a04dc46c90c50b0a080426d818905161ba401c4045800616b4022404b800605f409d80170032002c1b680a7055a07eca3b9163136a271414589bb2c690116adc87ef02a2574a020c00305561f9201ac9c1006a56d47544035829a051c7c640298b56000a00cc0170006004409d817d0f22006401495e700da03e414e808c805300643c884db129d00663c885570276002c10982ad00520db400c4029878a555a00cc003001604ec0be888900310046008813b005200dc01a804100da023401fc4c9000500de2a38002806b00a400180892b3d) (q (ReplayFast.packedGroup 5 0x1c6489980cf048e519a003cb1f16722ca41628001072643bc3b0800b002a0f2c0d38b71079221d453586a902ba1cc436e82070cb61c541c891330efa01a4387802927de4e82002c001001600540018b3916a6439c42987cb109a43bc1d0802f16de002458780050bba069a002c0010016005402780390e5244cc32d86810dba1a8c4358065026e001a001c001001600541e5800f05a200145a9801916de000c1408b0f0a4a0c4c03140198136003a002c001074a0014004800b005e003c04d959717b1001600083a5001e002c00a83cb0032343c1cb93e3109a43cc4118c6301ee001468889870de2493c60886a3040e005c1364019801e002c02b8d1105ca00da007c00f00220064000800b002a008c62a839327c6213487983a5079600dc60880170036059c07b81170e96014a011c00100320e94007800b002a00bc0128c710022008c6174025801e063c005801900020054008802118e630c4011c363002e009401f8030804300041d2800b00462f8c1fa8005109900660078001001600545a98b29072600645b7818f00c62dc41eb801110a62c7c3e586a90dba196c010913280330004005801505020044292400f8002003c5a98b0f003200245b7839f00be018a007c00f177a315400083a5001655bc42690f30796318c1b1800501ee344401389871a1e05dc608400f80020e940058015005e00245c88bd907260f5c426800f00ae2f6a007c00500010026005800f0001000e0048002801f003c001403184de000a00dc01b000500be4aa8002804b46dc0014023ab8a000a00cd4c70005005e0628002802b0a9c001400b8032000c0008b6907960094653800b1a661d8c1e0805f1a620e5c00a80311852006c00b80f6802b000c00c800b1a660f2c0128ca70782017c69883970ec60e940268bd307ae531c4268d0b21e603d2005c00300320e94002884d001608ac5e9400b801600161e590f3000a318c6768029002a03da005c0190796009465383a5109a0fd4acb8c6a80030064000800b19a9000600580011689001687985b30f8e03da000c0190006002c0068cbd0002008c0268bad046a02ac00980031802001406283af021d008e00c800300160004017818f00720154640804b0172022c3ff87eb007e008a017c0190006002c0068cbd0002336401f826f002602e460080c507460dcc07785810d461f9c07b86f121e6022c6404013804244da002c019000602e41168c008003002c000800d1979000600180190016336cae28c010906000411a866b00763362000c0030032120c0058cdb2b8a300401a87af002600fc0178001006248648dd81370066001201ac0030016) (ReplayFast.packedGroup 3 0x560034000800b002a000c002800719260ce401680171a22004c6084007800200141d28009001600bc0018015000e32ac4178bd9067200b487380bf002e34dc4268c2f24361b3c41c82cd0625001e0008005074a0024001800b002a001c5d08339005a005c5ed805516fd001e00385dd000a00040058015079603dc10d83d2800f0004002800b000600541e5888900220f4c01080f7003e30c465681ff18e500160018001001600541e58b5316720e84017800916de2c3c3c690e7109a213c42988350f9600141b68b2900220074003804f0072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41029 : (runProg 6 (evenMask 217) (s41029,get4 s41029 0) p41029).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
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
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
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
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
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
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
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
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h60 h64 h72 h76 h78 h80 h84 h94 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s41029 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3465,(R Z7521 u64 64),(R u1 Z3 1)⟩,⟨(R u84 Z1039 84),Z4548,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1735,(R (R Z5539 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u113 Z2557 113),Z6500,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u12 Z146 12),Z3719,(R Z7704 u64 64),(R u12 Z146 12)⟩,⟨Z1190,(R (R Z4728 u60 60) u124 124),Z1190,Z1190⟩,⟨(R u109 Z1917 109),(R (R Z5660 u60 60) u124 124),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2769,Z6742,Z2769,Z2769⟩⟩,⟨⟨(R Z455 u77 77),(R Z3994 u72 72),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1343,Z5208,Z1343,Z1343⟩,⟨(R (R u106 Z2187 106) u110 110),Z5806,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u104 Z2885 104),(R Z6873 u64 64),(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4356,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u29 Z1477 29),Z5429,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2395 45),Z6148,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3232 u64 64),(R Z7166 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3534,(R Z7587 u64 64),(R u65 Z28 65)⟩,⟨Z1102,Z4588,Z1102,Z1102⟩,⟨Z1789,Z5577,Z1789,Z1789⟩,⟨(R u113 Z2605 113),Z6564,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3771,(R Z7758 u64 64),(R Z244 u77 77)⟩,⟨Z1215,(R Z4801 u72 72),Z1215,Z1215⟩,⟨Z1969,(R (R Z5699 u60 60) u124 124),Z1969,Z1969⟩,⟨Z2786,Z6767,Z2786,Z2786⟩⟩,⟨⟨(R u12 Z522 12),(R (R (R Z4038 u60 60) u72 72) u124 124),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1374,Z5233,Z1374,Z1374⟩,⟨Z2225,(R (R Z5860 u60 60) u124 124),Z2225,Z2225⟩,⟨(R u106 Z2978 106),Z6947,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u84 Z922 84),Z4406,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1554 29),(R (R Z5451 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6216,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3294,Z7242,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,Z7638,(R u65 Z62 65)⟩,⟨Z1131,Z4619,Z1131,Z1131⟩,⟨Z1832,Z5597,Z1832,Z1832⟩,⟨(R u84 Z2664 84),(R Z6652 u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z303,Z3827,(R Z7796 u64 64),Z303⟩,⟨(R Z1251 u72 72),(R Z4825 u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u103 Z2029 103),Z5724,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2823 103),Z6815,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u12 Z568 12),Z4207,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1396,Z5263,Z1396,Z1396⟩,⟨(R u12 Z2251 12),Z5976,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3037,Z7017,Z3037,Z3037⟩⟩,⟨⟨(R u84 Z968 84),(R (R Z4460 u60 60) u124 124),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u93 Z1592 93),Z5494,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2508 113),(R Z6292 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3325,Z7337,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3637,(R Z7672 u64 64),(R u1 Z100 1)⟩,⟨Z1160,(R (R Z4700 u60 60) u124 124),Z1160,Z1160⟩,⟨(R u104 Z1856 104),Z5642,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2742,(R Z6708 u64 64),Z2742,Z2742⟩⟩,⟨⟨Z354,Z3874,(R Z7848 u64 64),Z354⟩,⟨Z1309,(R Z4862 u72 72),Z1309,Z1309⟩,⟨(R u109 Z2121 109),(R (R Z5758 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2866 u40 40) u64 64),Z6839,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4248,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u12 Z1419 12),Z5303,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2312 45),Z6057,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7111,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u84 Z1023 84),Z4506,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u80 Z1642 80),Z5516,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2525 49),Z6444,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3382,(R Z7387 u64 64),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3493,Z7536,(R u1 Z12 1)⟩,⟨(R u29 Z1044 29),Z4567,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1750,Z5546,Z1750,Z1750⟩,⟨(R u49 Z2577 49),Z6520,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3735,(R Z7717 u64 64),(R u84 Z177 84)⟩,⟨Z1196,(R Z4770 u72 72),Z1196,Z1196⟩,⟨(R Z1946 u40 40),Z5668,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2774,(R Z6747 u64 64),Z2774,Z2774⟩⟩,⟨⟨(R u78 Z491 78),(R Z4002 u72 72),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1353,Z5216,Z1353,Z1353⟩,⟨Z2198,Z5810,Z2198,Z2198⟩,⟨(R u49 Z2895 49),Z6878,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4362,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1492 93),Z5433,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2411 109),Z6164,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3237,Z7177,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3542,Z7614,(R u65 Z32 65)⟩,⟨Z1114,Z4602,Z1114,Z1114⟩,⟨Z1800,(R (R Z5581 u60 60) u124 124),Z1800,Z1800⟩,⟨(R u113 Z2615 113),Z6576,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z260,Z3794,(R Z7767 u64 64),Z260⟩,⟨(R Z1224 u20 20),(R Z4809 u72 72),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u104 (R u103 Z2007 103) 104),Z5704,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2796,(R Z6778 u64 64),Z2796,Z2796⟩⟩,⟨⟨Z554,(R Z4043 u72 72),Z554,Z554⟩,⟨Z1382,(R (R Z5244 u60 60) u124 124),Z1382,Z1382⟩,⟨Z2232,Z5865,Z2232,Z2232⟩,⟨Z2990,Z6960,Z2990,Z2990⟩⟩,⟨⟨Z926,Z4414,Z926,Z926⟩,⟨(R u29 Z1564 29),Z5459,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u104 (R u80 Z2479 80) 104),Z6244,(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩,⟨Z3305,(R Z7277 u64 64),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3596,(R Z7642 u64 64),(R u65 Z66 65)⟩,⟨Z1140,(R (R Z4682 u60 60) u124 124),Z1140,Z1140⟩,⟨(R Z1840 u40 40),Z5606,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R Z2675 u124 124),Z6668,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z323 u39 39),Z3847,(R Z7829 u64 64),(R Z323 u39 39)⟩,⟨(R u29 Z1261 29),(R Z4836 u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u104 (R u103 Z2061 103) 104),Z5741,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u103 Z2830 103),Z6820,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u12 Z575 12),Z4219,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1403,Z5272,Z1403,Z1403⟩,⟨(R u106 Z2270 106),Z5988,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3043,Z7042,Z3043,Z3043⟩⟩,⟨⟨(R u84 Z972 84),Z4470,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1604,Z5498,Z1604,Z1604⟩,⟨(R u113 Z2512 113),Z6380,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3333,Z7344,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3644,(R Z7684 u64 64),(R u1 Z104 1)⟩,⟨Z1170,(R (R Z4711 u60 60) u124 124),Z1170,Z1170⟩,⟨(R u104 Z1861 104),Z5646,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2746,Z6720,Z2746,Z2746⟩⟩,⟨⟨(R Z374 u16 16),Z3879,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1321,(R (R (R Z4873 u60 60) u72 72) u124 124),Z1321,Z1321⟩,⟨(R u106 Z2165 106),Z5777,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2871,(R Z6847 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R Z746 u16 16),Z4319,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u84 Z1444 84),(R (R Z5307 u60 60) u124 124),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2322 109),Z6084,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3158,Z7119,Z3158,Z3158⟩⟩,⟨⟨(R u84 Z1027 84),Z4516,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1654 u94 94),Z5522,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u49 Z2529 49),Z6452,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3393,(R Z7500 u64 64),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,Z7559,(R u65 Z20 65)⟩,⟨(R u29 Z1057 29),Z4571,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u106 Z1756 106),(R (R Z5556 u60 60) u124 124),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2587 49),(R Z6532 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3760,(R Z7726 u64 64),(R u1 Z195 1)⟩,⟨Z1200,(R Z4775 u72 72),Z1200,Z1200⟩,⟨(R u104 Z1951 104),Z5676,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2778,Z6752,Z2778,Z2778⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),(R Z4014 u72 72),(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨(R Z1358 u94 94),Z5220,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2211,(R (R Z5815 u60 60) u124 124),Z2211,Z2211⟩,⟨(R u113 Z2933 113),Z6890,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z883,Z4370,Z883,Z883⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u94 94),(R (R Z5440 u60 60) u124 124),(R (R u93 (R Z1499 u77 77) 93) u94 94),(R (R u93 (R Z1499 u77 77) 93) u94 94)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6184,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3254,Z7215,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3555,Z7625,(R u1 Z37 1)⟩,⟨Z1119,Z4608,Z1119,Z1119⟩,⟨Z1815,(R (R Z5585 u60 60) u124 124),Z1815,Z1815⟩,⟨Z2628,Z6592,Z2628,Z2628⟩⟩,⟨⟨(R u78 Z282 78),Z3813,Z7778,(R u78 Z282 78)⟩,⟨Z1231,(R Z4814 u72 72),Z1231,Z1231⟩,⟨(R u104 (R u103 Z2011 103) 104),Z5712,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R Z2811 u39 39),Z6799,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z558,(R Z4048 u72 72),Z558,Z558⟩,⟨Z1388,Z5249,Z1388,Z1388⟩,⟨Z2237,(R (R Z5869 u60 60) u124 124),Z2237,Z2237⟩,⟨Z2999,Z6975,Z2999,Z2999⟩⟩,⟨⟨Z953,Z4426,Z953,Z953⟩,⟨(R u29 Z1568 29),Z5467,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2492 49),Z6256,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3313 u124 124),(R Z7289 u64 64),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3616,(R Z7651 u64 64),(R u65 Z70 65)⟩,⟨(R Z1146 u94 94),Z4688,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1848,Z5619,Z1848,Z1848⟩,⟨(R u113 Z2713 113),Z6681,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z340,Z3853,Z7834,Z340⟩,⟨(R u93 Z1281 93),(R Z4847 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u104 Z2070 104),Z5745,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2835,Z6827,Z2835,Z2835⟩⟩,⟨⟨(R u12 Z585 12),Z4235,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1408,Z5281,Z1408,Z1408⟩,⟨(R u45 Z2298 45),Z6008,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3047 u124 124),Z7061,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z988,Z4490,Z988,Z988⟩,⟨(R Z1627 u16 16),Z5502,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2516 113),Z6408,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3341,Z7349,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3651,Z7690,(R u65 Z118 65)⟩,⟨Z1175,Z4716,Z1175,Z1175⟩,⟨Z1868,(R (R Z5650 u60 60) u124 124),Z1868,Z1868⟩,⟨Z2751,Z6731,Z2751,Z2751⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z3883,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1328,(R (R (R Z4895 u60 60) u72 72) u124 124),Z1328,Z1328⟩,⟨(R u106 Z2172 106),(R (R Z5783 u60 60) u124 124),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2877,Z6852,Z2877,Z2877⟩⟩,⟨⟨(R u80 Z756 80),Z4327,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1469 29),(R (R Z5311 u60 60) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2331 45),Z6104,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3182 u64 64),(R Z7127 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u84 Z1031 84),Z4534,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5529 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),Z6472,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3403,Z7505,Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,Z7568,(R u65 Z24 65)⟩,⟨(R u93 Z1082 93),(R (R Z4578 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1773,Z5573,Z1773,Z1773⟩,⟨(R u49 Z2591 49),Z6548,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3764,Z7735,(R u65 Z227 65)⟩,⟨Z1205,(R Z4782 u72 72),Z1205,Z1205⟩,⟨Z1960,Z5694,Z1960,Z1960⟩,⟨Z2782,Z6759,Z2782,Z2782⟩⟩,⟨⟨(R u12 Z513 12),(R Z4027 u72 72),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1363,Z5229,Z1363,Z1363⟩,⟨Z2220,Z5856,Z2220,Z2220⟩,⟨Z2946,Z6912,Z2946,Z2946⟩⟩,⟨⟨(R Z906 u20 20),Z4386,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1505 29),Z5444,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6196,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3261,Z7231,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3572,Z7633,(R u1 Z42 1)⟩,⟨Z1124,Z4614,Z1124,Z1124⟩,⟨Z1822,Z5593,Z1822,Z1822⟩,⟨(R (R Z2652 u20 20) u60 60),Z6636,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z292,Z3821,Z7789,Z292⟩,⟨(R u84 Z1238 84),(R Z4821 u72 72),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u103 Z2016 103),Z5720,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2819 103),(R Z6805 u64 64),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z562 u76 76),Z4198,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1392,(R (R Z5255 u60 60) u124 124),Z1392,Z1392⟩,⟨Z2241,Z5956,Z2241,Z2241⟩,⟨Z3017,Z6987,Z3017,Z3017⟩⟩,⟨⟨(R Z959 u20 20),Z4447,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1582 93),Z5475,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2502 49),Z6276,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3317,Z7332,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3620,Z7658,(R u1 Z90 1)⟩,⟨Z1151,Z4696,Z1151,Z1151⟩,⟨Z1852,Z5638,Z1852,Z1852⟩,⟨Z2731,Z6692,Z2731,Z2731⟩⟩,⟨⟨(R u103 Z344 103),Z3861,Z7844,(R u103 Z344 103)⟩,⟨(R u93 Z1293 93),(R Z4855 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2096 45),(R (R Z5750 u60 60) u124 124),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2847,Z6832,Z2847,Z2847⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z4243 u60 60) u124 124),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1412,Z5299,Z1412,Z1412⟩,⟨(R u45 Z2303 45),Z6024,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3051,Z7100,Z3051,Z3051⟩⟩,⟨⟨(R u84 Z1019 84),Z4499,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z5506 u60 60) u124 124),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),Z6428,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3357,Z7363,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3675,Z7698,(R u65 Z129 65)⟩,⟨Z1180,(R (R Z4723 u60 60) u124 124),Z1180,Z1180⟩,⟨(R u109 Z1905 109),Z5654,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2757,Z6737,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z434 65),(R Z3983 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1336,(R Z4900 u72 72),Z1336,Z1336⟩,⟨(R u106 Z2182 106),Z5802,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2881,Z6863,Z2881,Z2881⟩⟩,⟨⟨(R Z776 u77 77),Z4350,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u29 Z1473 29),Z5425,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2383 45),Z6128,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R Z3207 u94 94) u110 110),Z7154,(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩,⟨⟨(R u84 Z1035 84),(R (R Z4542 u60 60) u124 124),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5533,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),Z6488,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3460,Z7509,Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3488,(R Z7530 u64 64),(R u1 Z4 1)⟩,⟨(R u84 Z1040 84),Z4550,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1736 u42 42),Z5540,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2558 113),Z6508,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u12 Z152 12),Z3722,Z7712,(R u12 Z152 12)⟩,⟨Z1191,Z4730,Z1191,Z1191⟩,⟨Z1924,Z5661,Z1924,Z1924⟩,⟨Z2770,Z6743,Z2770,Z2770⟩⟩,⟨⟨Z459,(R Z3996 u72 72),Z459,Z459⟩,⟨Z1347,Z5210,Z1347,Z1347⟩,⟨(R (R u106 Z2188 106) u110 110),Z5807,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u104 Z2886 104),Z6875,(R u104 Z2886 104),(R u104 Z2886 104)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4358 u60 60) u124 124),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1483 29),Z5430,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2398 45),Z6152,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3233 u64 64),(R Z7169 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3536,(R Z7596 u64 64),(R u65 Z29 65)⟩,⟨Z1107,Z4597,Z1107,Z1107⟩,⟨(R Z1791 u39 39),(R (R Z5578 u60 60) u124 124),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2612 113),(R Z6565 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z247,Z3773,Z7761,Z247⟩,⟨Z1216,(R Z4802 u72 72),Z1216,Z1216⟩,⟨(R Z1975 u110 110),Z5700,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2787,Z6768,Z2787,Z2787⟩⟩,⟨⟨Z531,(R (R (R Z4039 u60 60) u72 72) u124 124),Z531,Z531⟩,⟨Z1375,Z5234,Z1375,Z1375⟩,⟨Z2229,(R (R Z5861 u60 60) u124 124),Z2229,Z2229⟩,⟨Z2979,Z6948,Z2979,Z2979⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4410 u60 60) u124 124),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1555 29),Z5453,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z6220,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3298,Z7243,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,Z7639,(R u65 Z63 65)⟩,⟨Z1133,Z4620,Z1133,Z1133⟩,⟨Z1833,Z5603,Z1833,Z1833⟩,⟨(R u84 Z2667 84),Z6656,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z306,Z3829,(R Z7822 u64 64),Z306⟩,⟨Z1254,(R Z4826 u72 72),Z1254,Z1254⟩,⟨(R u104 (R u103 Z2057 103) 104),Z5738,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u103 Z2827 103),(R Z6817 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u12 Z569 12),Z4210,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1400,Z5264,Z1400,Z1400⟩,⟨(R u12 Z2260 12),Z5980,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3038,(R Z7021 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R u84 Z969 84),Z4462,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u93 Z1593 93),Z5495,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2509 113),Z6356,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3327,Z7341,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3639,(R Z7677 u64 64),(R u1 Z101 1)⟩,⟨Z1161,Z4702,Z1161,Z1161⟩,⟨(R u104 Z1857 104),Z5643,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2743,(R Z6712 u64 64),Z2743,Z2743⟩⟩,⟨⟨Z356,Z3875,(R Z7850 u64 64),Z356⟩,⟨Z1315,(R Z4863 u72 72),Z1315,Z1315⟩,⟨(R u109 Z2122 109),Z5774,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2867,Z6841,Z2867,Z2867⟩⟩,⟨⟨(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),Z4250,(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110)⟩,⟨(R u12 Z1425 12),(R (R Z5304 u60 60) u124 124),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2318 109),Z6059,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7112,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u84 Z1024 84),Z4507,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u80 Z1649 80),(R (R Z5518 u60 60) u124 124),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2526 49),(R Z6448 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3384,Z7390,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3495,(R Z7538 u64 64),(R u1 Z13 1)⟩,⟨(R u29 Z1050 29),Z4568,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u106 Z1753 106),(R (R Z5548 u60 60) u124 124),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2578 49),Z6524,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3756,Z7718,(R u84 Z183 84)⟩,⟨Z1197,(R Z4771 u72 72),Z1197,Z1197⟩,⟨(R Z1947 u40 40),(R (R Z5669 u60 60) u124 124),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2775,Z6748,Z2775,Z2775⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),(R Z4006 u72 72),(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨(R Z1354 u94 94),Z5217,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2199,(R (R Z5811 u60 60) u124 124),Z2199,Z2199⟩,⟨(R u113 Z2921 113),(R Z6880 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4364,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1493 93),Z5437,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6168 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3242,Z7181,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3545,(R Z7617 u64 64),(R u65 Z34 65)⟩,⟨Z1116,Z4604,Z1116,Z1116⟩,⟨(R u103 Z1808 103),Z5582,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2616 113),Z6580,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z263,Z3799,(R Z7768 u64 64),Z263⟩,⟨(R Z1226 u20 20),(R (R (R Z4810 u60 60) u72 72) u124 124),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u104 (R u103 Z2008 103) 104),(R (R Z5705 u60 60) u124 124),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z2802,Z6793,Z2802,Z2802⟩⟩,⟨⟨Z555,(R Z4044 u72 72),Z555,Z555⟩,⟨Z1383,Z5245,Z1383,Z1383⟩,⟨Z2233,(R (R Z5866 u60 60) u124 124),Z2233,Z2233⟩,⟨(R u106 Z2991 106),(R Z6970 u64 64),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z927,Z4418,Z927,Z927⟩,⟨(R u29 Z1565 29),Z5460,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u80 Z2480 80),Z6247,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3306,Z7278,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,Z7643,(R u65 Z67 65)⟩,⟨(R Z1142 u94 94),(R (R Z4683 u60 60) u124 124),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u104 Z1845 104),Z5607,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2682 49),(R Z6672 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z324 u39 39),Z3849,(R Z7831 u64 64),(R Z324 u39 39)⟩,⟨(R u29 Z1266 29),(R Z4840 u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u104 (R u103 Z2062 103) 104),Z5742,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨Z2831,Z6822,Z2831,Z2831⟩⟩,⟨⟨(R u12 Z579 12),Z4220,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1404,(R (R Z5274 u60 60) u124 124),Z1404,Z1404⟩,⟨Z2273,Z5992,Z2273,Z2273⟩,⟨Z3044,Z7046,Z3044,Z3044⟩⟩,⟨⟨Z979,Z4471,Z979,Z979⟩,⟨Z1606,Z5499,Z1606,Z1606⟩,⟨(R u113 Z2513 113),Z6384,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3335,Z7346,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3645,(R Z7686 u64 64),(R u65 Z115 65)⟩,⟨Z1171,(R (R Z4712 u60 60) u124 124),Z1171,Z1171⟩,⟨(R u104 Z1862 104),(R (R Z5647 u60 60) u124 124),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2748,Z6724,Z2748,Z2748⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3880,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1322,(R Z4874 u72 72),Z1322,Z1322⟩,⟨(R u106 Z2166 106),Z5778,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u104 Z2872 104),Z6849,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R Z747 u16 16),Z4320,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u84 Z1450 84),Z5308,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2323 109),Z6088,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3179 u64 64),Z7121,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u84 Z1028 84),Z4518,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5526,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),Z6456,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3395,Z7501,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,(R Z7560 u64 64),(R u65 Z21 65)⟩,⟨(R u93 Z1070 93),Z4572,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u106 Z1758 106),Z5557,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2588 49),Z6536,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3761,(R Z7729 u64 64),(R u1 Z206 1)⟩,⟨Z1201,(R Z4778 u72 72),Z1201,Z1201⟩,⟨(R u104 Z1954 104),(R (R Z5677 u60 60) u124 124),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2779,Z6753,Z2779,Z2779⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),(R Z4015 u72 72),(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,⟨(R Z1359 u94 94),Z5221,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2212,Z5853,Z2212,Z2212⟩,⟨(R u113 Z2934 113),Z6894,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z900,Z4374,Z900,Z900⟩,⟨(R u29 Z1501 29),Z5441,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6185,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3255,Z7216,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3563,(R Z7626 u64 64),(R u1 Z38 1)⟩,⟨Z1120,(R (R Z4610 u60 60) u124 124),Z1120,Z1120⟩,⟨Z1818,Z5586,Z1818,Z1818⟩,⟨(R Z2649 u60 60),Z6596,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z283,Z3816,Z7780,Z283⟩,⟨(R u84 Z1232 84),(R Z4815 u72 72),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u104 (R u103 Z2012 103) 104),(R (R Z5714 u60 60) u124 124),(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨(R Z2812 u39 39),Z6801,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R Z559 u76 76),Z4194,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1389,Z5252,Z1389,Z1389⟩,⟨Z2238,(R (R Z5870 u60 60) u124 124),Z2238,Z2238⟩,⟨Z3011,(R Z6981 u64 64),Z3011,Z3011⟩⟩,⟨⟨Z954,Z4431,Z954,Z954⟩,⟨(R u29 Z1569 29),Z5468,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2493 49),Z6260,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3314,Z7308,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3617,Z7653,(R u65 Z71 65)⟩,⟨(R Z1147 u94 94),Z4690,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u104 Z1849 104),Z5620,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2714 113),Z6683,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3854,Z7835,(R u103 Z341 103)⟩,⟨(R u93 Z1286 93),(R Z4848 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u104 Z2073 104),Z5746,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2840,(R Z6828 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4236,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1409,(R (R Z5282 u60 60) u124 124),Z1409,Z1409⟩,⟨(R u45 Z2299 45),Z6012,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3048 u124 124),(R Z7067 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u84 Z1016 84),Z4492,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1628 u64 64),(R (R Z5503 u60 60) u124 124),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2517 113),Z6412,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3351,Z7351,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3654,Z7691,(R u65 Z125 65)⟩,⟨Z1177,Z4718,Z1177,Z1177⟩,⟨Z1871,(R (R Z5651 u60 60) u124 124),Z1871,Z1871⟩,⟨Z2752,Z6734,Z2752,Z2752⟩⟩,⟨⟨(R u1 Z408 1),Z3885,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1329,(R Z4897 u72 72),Z1329,Z1329⟩,⟨(R u106 Z2176 106),Z5785,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u104 Z2878 104),Z6853,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R u80 Z757 80),Z4332,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1470 29),Z5312,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2332 45),Z6108,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3183,(R Z7136 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u84 Z1032 84),Z4536,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5530,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2550 113),Z6476,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3405,Z7506,Z3405,Z3405⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3527,Z7571,(R u65 Z25 65)⟩,⟨(R u93 Z1083 93),(R (R Z4579 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1786 u39 39),(R (R Z5574 u60 60) u124 124),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2602 113),Z6552,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3765,(R Z7740 u64 64),(R u65 Z232 65)⟩,⟨Z1209,(R Z4783 u72 72),Z1209,Z1209⟩,⟨(R u104 Z1962 104),(R (R Z5695 u60 60) u124 124),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2783,Z6760,Z2783,Z2783⟩⟩,⟨⟨(R u12 Z516 12),(R Z4030 u72 72),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1368,Z5230,Z1368,Z1368⟩,⟨Z2221,(R (R Z5857 u60 60) u124 124),Z2221,Z2221⟩,⟨Z2953,(R Z6916 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R Z907 u20 20),Z4398,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1507 29),Z5445,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6200,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3263,(R Z7237 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3574,Z7634,(R u1 Z43 1)⟩,⟨Z1125,Z4615,Z1125,Z1125⟩,⟨Z1826,Z5594,Z1826,Z1826⟩,⟨(R (R Z2653 u20 20) u60 60),Z6640,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u78 Z293 78),Z3823,(R Z7790 u64 64),(R u78 Z293 78)⟩,⟨(R u84 Z1240 84),(R Z4822 u72 72),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u103 Z2019 103),Z5721,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2820,Z6806,Z2820,Z2820⟩⟩,⟨⟨(R Z563 u76 76),Z4200,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1393,Z5257,Z1393,Z1393⟩,⟨Z2242,Z5960,Z2242,Z2242⟩,⟨Z3018,Z6990,Z3018,Z3018⟩⟩,⟨⟨(R Z960 u20 20),Z4450,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1583 93),Z5476,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2505 49),Z6280,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3318,Z7333,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,(R Z7659 u64 64),(R u1 Z91 1)⟩,⟨Z1154,(R (R Z4697 u60 60) u124 124),Z1154,Z1154⟩,⟨Z1853,Z5639,Z1853,Z1853⟩,⟨Z2734,Z6696,Z2734,Z2734⟩⟩,⟨⟨(R u103 Z345 103),Z3866,(R Z7845 u64 64),(R u103 Z345 103)⟩,⟨(R u93 Z1299 93),(R (R (R Z4856 u60 60) u72 72) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z5751 u60 60) u124 124),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2853,Z6833,Z2853,Z2853⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z4244 u60 60) u124 124),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1413,(R (R Z5300 u60 60) u124 124),Z1413,Z1413⟩,⟨(R u45 Z2304 45),(R Z6028 u64 64),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7106 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u84 Z1020 84),(R (R Z4502 u60 60) u124 124),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z5507 u60 60) u124 124),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨Z2522,Z6432,Z2522,Z2522⟩,⟨Z3359,(R Z7369 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3677,Z7699,(R u65 Z130 65)⟩,⟨Z1181,(R (R Z4724 u60 60) u124 124),Z1181,Z1181⟩,⟨(R u109 Z1906 109),Z5657,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2762,Z6738,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z440 65),(R Z3984 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1337,(R (R (R Z4901 u60 60) u72 72) u124 124),Z1337,Z1337⟩,⟨(R (R u106 Z2183 106) u110 110),Z5803,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u104 Z2882 104),Z6864,(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4351,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u29 Z1474 29),Z5426,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2385 45),Z6132,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R (R Z3208 u94 94) u110 110),(R Z7157 u64 64),(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩,⟨⟨(R u84 Z1036 84),(R (R Z4543 u60 60) u124 124),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1712,Z5536,Z1712,Z1712⟩,⟨(R u113 Z2554 113),(R Z6489 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3462,Z7510,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3489,Z7532,(R u1 Z8 1)⟩,⟨(R u84 Z1041 84),Z4555,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1737 u42 42),Z5541,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2575,Z6512,Z2575,Z2575⟩⟩,⟨⟨(R u12 Z159 12),Z3729,Z7713,(R u12 Z159 12)⟩,⟨Z1193,Z4732,Z1193,Z1193⟩,⟨Z1943,Z5662,Z1943,Z1943⟩,⟨Z2771,Z6744,Z2771,Z2771⟩⟩,⟨⟨(R u12 Z462 12),(R Z3998 u72 72),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1348,Z5211,Z1348,Z1348⟩,⟨Z2189,(R (R Z5808 u60 60) u124 124),Z2189,Z2189⟩,⟨Z2888,Z6876,Z2888,Z2888⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4359 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1489 93),Z5431,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2409 109),Z6156,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3234 u64 64),(R Z7172 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3538,Z7598,(R u65 Z30 65)⟩,⟨Z1108,Z4599,Z1108,Z1108⟩,⟨(R u103 Z1796 103),Z5579,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2613 113),(R Z6567 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z250,Z3774,(R Z7762 u64 64),Z250⟩,⟨Z1217,(R Z4804 u72 72),Z1217,Z1217⟩,⟨(R u104 (R u103 Z2004 103) 104),Z5701,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2791,Z6770,Z2791,Z2791⟩⟩,⟨⟨Z550,(R (R (R Z4040 u60 60) u72 72) u124 124),Z550,Z550⟩,⟨Z1380,Z5238,Z1380,Z1380⟩,⟨Z2230,(R (R Z5863 u60 60) u124 124),Z2230,Z2230⟩,⟨(R u106 Z2982 106),Z6950,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4411 u60 60) u124 124),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1556 29),Z5455,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u104 (R u80 Z2470 80) 104),Z6224,(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,⟨Z3299,Z7244,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3594,Z7640,(R u65 Z64 65)⟩,⟨Z1134,Z4677,Z1134,Z1134⟩,⟨Z1834,Z5604,Z1834,Z1834⟩,⟨(R u84 Z2670 84),Z6660,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z308,Z3830,Z7825,Z308⟩,⟨(R u29 Z1255 29),(R Z4834 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 (R u103 Z2058 103) 104),Z5739,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨Z2828,Z6818,Z2828,Z2828⟩⟩,⟨⟨(R u12 Z573 12),Z4215,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1401,(R (R Z5265 u60 60) u124 124),Z1401,Z1401⟩,⟨(R (R Z2263 u42 42) u60 60),Z5981,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨Z3041,Z7029,Z3041,Z3041⟩⟩,⟨⟨(R u84 Z970 84),Z4463,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u93 Z1594 93),(R (R Z5496 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2510 113),Z6364,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3328,(R Z7342 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3641,Z7680,(R u1 Z102 1)⟩,⟨Z1167,Z4708,Z1167,Z1167⟩,⟨Z1859,(R (R Z5644 u60 60) u124 124),Z1859,Z1859⟩,⟨Z2744,Z6713,Z2744,Z2744⟩⟩,⟨⟨Z359,Z3877,(R Z7851 u64 64),Z359⟩,⟨Z1316,(R (R (R Z4865 u60 60) u72 72) u124 124),Z1316,Z1316⟩,⟨(R u109 Z2128 109),Z5775,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2868,Z6842,Z2868,Z2868⟩⟩,⟨⟨Z724,Z4252,Z724,Z724⟩,⟨Z1440,Z5305,Z1440,Z1440⟩,⟨(R u109 Z2319 109),Z6068,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7117 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u84 Z1025 84),Z4510,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u80 Z1651 80),Z5520,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2527 49),Z6449,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3385,(R Z7394 u64 64),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3496,(R Z7551 u64 64),(R u1 Z18 1)⟩,⟨(R u29 Z1051 29),Z4569,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1754,Z5553,Z1754,Z1754⟩,⟨(R u49 Z2579 49),Z6528,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3758,(R Z7722 u64 64),(R (R Z189 u72 72) u76 76)⟩,⟨Z1198,(R Z4772 u72 72),Z1198,Z1198⟩,⟨(R Z1948 u40 40),Z5674,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2776,Z6750,Z2776,Z2776⟩⟩,⟨⟨(R u106 Z495 106),(R Z4007 u72 72),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R Z1355 u94 94),Z5218,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2209,Z5812,Z2209,Z2209⟩,⟨(R u113 Z2927 113),(R Z6882 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4366,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1495 93),Z5438,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2420 109),Z6172,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3243,(R Z7187 u64 64),Z3243,Z3243⟩⟩⟩,⟨⟨⟨Z35,Z3546,Z7618,Z35⟩,⟨Z1117,Z4606,Z1117,Z1117⟩,⟨(R u103 Z1809 103),Z5583,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2617 113),Z6584,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z270,Z3800,Z7776,Z270⟩,⟨(R u84 Z1228 84),(R Z4811 u72 72),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u104 (R u103 Z2009 103) 104),(R (R Z5706 u60 60) u124 124),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2805,Z6794,Z2805,Z2805⟩⟩,⟨⟨Z556,(R Z4046 u72 72),Z556,Z556⟩,⟨Z1384,Z5246,Z1384,Z1384⟩,⟨Z2235,(R (R Z5867 u60 60) u124 124),Z2235,Z2235⟩,⟨(R u106 Z2992 106),Z6971,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z934,Z4422,Z934,Z934⟩,⟨(R u29 Z1566 29),(R (R Z5461 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u104 (R u80 Z2481 80) 104),Z6248,(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,⟨(R Z3311 u124 124),(R Z7282 u64 64),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,Z7645,(R u65 Z68 65)⟩,⟨(R Z1143 u94 94),(R (R Z4684 u60 60) u124 124),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1846,Z5612,Z1846,Z1846⟩,⟨Z2705,Z6676,Z2705,Z2705⟩⟩,⟨⟨(R Z325 u39 39),Z3850,(R Z7832 u64 64),(R Z325 u39 39)⟩,⟨(R u29 Z1267 29),(R Z4845 u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u104 (R u103 Z2064 103) 104),Z5743,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨(R u103 Z2832 103),Z6824,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u12 Z580 12),Z4230,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1406,Z5279,Z1406,Z1406⟩,⟨(R (R Z2293 u76 76) u124 124),Z5996,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3045,Z7056,Z3045,Z3045⟩⟩,⟨⟨Z980,Z4476,Z980,Z980⟩,⟨Z1611,(R (R Z5500 u60 60) u124 124),Z1611,Z1611⟩,⟨(R u113 Z2514 113),(R Z6400 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3337,Z7347,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3647,(R Z7687 u64 64),(R u65 Z116 65)⟩,⟨Z1172,Z4714,Z1172,Z1172⟩,⟨(R u104 Z1863 104),Z5648,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2749,Z6726,Z2749,Z2749⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z3881,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1323,(R Z4875 u72 72),Z1323,Z1323⟩,⟨(R u106 Z2170 106),Z5779,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u104 Z2874 104),Z6850,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨(R Z748 u16 16),Z4322,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5309,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2325 109),Z6092,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3180 u64 64),Z7123,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u84 Z1029 84),Z4519,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5527,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),Z6460,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3397,Z7502,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3503,(R Z7563 u64 64),(R u65 Z22 65)⟩,⟨(R u93 Z1076 93),Z4573,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1761,Z5558,Z1761,Z1761⟩,⟨(R u49 Z2589 49),Z6541,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3762,(R Z7732 u64 64),(R u65 Z221 65)⟩,⟨Z1203,(R Z4780 u72 72),Z1203,Z1203⟩,⟨Z1956,Z5678,Z1956,Z1956⟩,⟨Z2780,Z6755,Z2780,Z2780⟩⟩,⟨⟨(R u106 Z505 106),(R Z4016 u72 72),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1360,Z5223,Z1360,Z1360⟩,⟨Z2214,(R (R Z5854 u60 60) u124 124),Z2214,Z2214⟩,⟨(R u113 Z2939 113),(R Z6900 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z904 u20 20),Z4378,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1502 29),Z5442,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2424 109),Z6188,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3258,Z7227,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3564,(R Z7629 u64 64),(R u1 Z39 1)⟩,⟨Z1121,(R (R Z4611 u60 60) u124 124),Z1121,Z1121⟩,⟨Z1820,Z5587,Z1820,Z1820⟩,⟨(R (R Z2650 u20 20) u60 60),(R Z6600 u64 64),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u78 Z290 78),Z3818,(R Z7781 u64 64),(R u78 Z290 78)⟩,⟨(R u84 Z1234 84),(R Z4817 u72 72),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u104 (R u103 Z2013 103) 104),Z5716,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u103 Z2816 103),Z6802,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z560 u76 76),Z4195,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1390,Z5253,Z1390,Z1390⟩,⟨Z2239,Z5871,Z2239,Z2239⟩,⟨Z3012,Z6983,Z3012,Z3012⟩⟩,⟨⟨(R Z957 u20 20),Z4435,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1580 93),(R (R Z5470 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2495 49),Z6268,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3315 u124 124),(R Z7319 u64 64),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3618,Z7655,Z88⟩,⟨Z1148,Z4694,Z1148,Z1148⟩,⟨(R u104 Z1850 104),(R (R Z5622 u60 60) u124 124),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2720 113),Z6684,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3855,(R Z7836 u64 64),(R u103 Z342 103)⟩,⟨(R u93 Z1287 93),(R Z4850 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u104 (R Z2082 u72 72) 104),(R (R Z5747 u60 60) u124 124),(R u104 (R Z2082 u72 72) 104),(R u104 (R Z2082 u72 72) 104)⟩,⟨Z2841,Z6829,Z2841,Z2841⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4238,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1410,Z5283,Z1410,Z1410⟩,⟨(R u45 Z2301 45),Z6016,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3049 u124 124),Z7083,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u84 Z1017 84),Z4494,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5504,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2518 113),Z6416,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3352,(R Z7352 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3656,Z7692,(R u65 Z126 65)⟩,⟨Z1178,Z4719,Z1178,Z1178⟩,⟨(R u45 Z1879 45),Z5652,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2753,Z6735,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z414 1),Z3886,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1330,(R (R (R Z4898 u60 60) u72 72) u124 124),Z1330,Z1330⟩,⟨(R u106 Z2177 106),(R (R Z5786 u60 60) u124 124),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2879,Z6854,Z2879,Z2879⟩⟩,⟨⟨(R u80 Z758 80),Z4336,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1471 29),Z5418,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2337 45),Z6120,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3195,Z7138,Z3195,Z3195⟩⟩,⟨⟨(R u84 Z1033 84),Z4537,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5531,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2551 113),Z6480,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3417,Z7507,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3528,(R Z7577 u64 64),(R u65 Z26 65)⟩,⟨Z1091,(R (R Z4580 u60 60) u124 124),Z1091,Z1091⟩,⟨(R Z1787 u39 39),Z5575,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2603 113),Z6556,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3767,Z7748,(R u65 Z233 65)⟩,⟨Z1210,(R Z4799 u72 72),Z1210,Z1210⟩,⟨(R u104 Z1963 104),Z5697,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2784,(R Z6763 u64 64),Z2784,Z2784⟩⟩,⟨⟨(R u12 Z518 12),(R Z4034 u72 72),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1369,Z5231,Z1369,Z1369⟩,⟨Z2223,Z5858,Z2223,Z2223⟩,⟨Z2964,Z6921,Z2964,Z2964⟩⟩,⟨⟨(R u84 Z920 84),Z4402,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1509 29),Z5448,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6208,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3292,Z7238,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3575,Z7636,(R u1 Z44 1)⟩,⟨Z1127,Z4616,Z1127,Z1127⟩,⟨Z1827,(R (R Z5595 u60 60) u124 124),Z1827,Z1827⟩,⟨(R (R Z2654 u20 20) u60 60),Z6644,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R Z296 u72 72),Z3825,(R Z7793 u64 64),(R Z296 u72 72)⟩,⟨Z1242,(R (R (R Z4823 u60 60) u72 72) u124 124),Z1242,Z1242⟩,⟨(R u103 Z2021 103),(R (R Z5722 u60 60) u124 124),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2821 103),Z6809,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z564,Z4202,Z564,Z564⟩,⟨Z1394,Z5259,Z1394,Z1394⟩,⟨Z2247,Z5964,Z2247,Z2247⟩,⟨(R Z3020 u60 60),(R Z6991 u64 64),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z962,(R (R Z4458 u60 60) u124 124),Z962,Z962⟩,⟨(R u93 Z1590 93),(R (R Z5478 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2506 113),Z6284,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3319,Z7334,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3633,Z7669,(R u1 Z92 1)⟩,⟨Z1155,(R (R Z4698 u60 60) u124 124),Z1155,Z1155⟩,⟨Z1854,(R (R Z5640 u60 60) u124 124),Z1854,Z1854⟩,⟨Z2736,(R Z6700 u64 64),Z2736,Z2736⟩⟩,⟨⟨(R u103 Z346 103),Z3868,Z7846,(R u103 Z346 103)⟩,⟨Z1304,(R Z4857 u72 72),Z1304,Z1304⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5752,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R (R Z2864 u40 40) u64 64),Z6837,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4246,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1414,Z5301,Z1414,Z1414⟩,⟨(R u45 Z2305 45),Z6036,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7107,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u84 Z1021 84),(R (R Z4503 u60 60) u124 124),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u80 Z1638 80),Z5508,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2523 49),Z6436,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3372,Z7379,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z139,Z3679,Z7700,Z139⟩,⟨Z1186,(R (R Z4726 u60 60) u124 124),Z1186,Z1186⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5658,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2764,Z6739,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z446 65),(R Z3990 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1341,(R (R (R Z4902 u60 60) u72 72) u124 124),Z1341,Z1341⟩,⟨(R (R u106 Z2184 106) u110 110),(R (R Z5804 u60 60) u124 124),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u104 Z2883 104),Z6865,(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4352,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u29 Z1475 29),Z5427,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2386 45),Z6136,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R (R Z3209 u94 94) u110 110),Z7158,(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨(R u84 Z1037 84),(R (R Z4544 u60 60) u124 124),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1733 u42 42),Z5537,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2555 113),(R Z6492 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3463,(R Z7511 u64 64),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3491,Z7534,(R u1 Z11 1)⟩,⟨Z1042,Z4556,Z1042,Z1042⟩,⟨(R u106 Z1749 106),Z5545,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2576 49),Z6516,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3733,Z7716,(R Z164 u20 20)⟩,⟨Z1195,(R Z4769 u72 72),Z1195,Z1195⟩,⟨(R Z1945 u40 40),Z5667,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2773,Z6745,Z2773,Z2773⟩⟩,⟨⟨(R (R Z484 u14 14) u42 42),(R Z3999 u72 72),(R (R Z484 u14 14) u42 42),(R (R Z484 u14 14) u42 42)⟩,⟨Z1349,Z5213,Z1349,Z1349⟩,⟨Z2197,Z5809,Z2197,Z2197⟩,⟨Z2893,(R Z6877 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4360 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1490 93),Z5432,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6160,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3235 u64 64),Z7176,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3540,(R Z7604 u64 64),(R u65 Z31 65)⟩,⟨Z1111,Z4601,Z1111,Z1111⟩,⟨Z1799,Z5580,Z1799,Z1799⟩,⟨(R u113 Z2614 113),(R Z6568 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z259,Z3793,(R Z7765 u64 64),Z259⟩,⟨Z1221,(R Z4807 u72 72),Z1221,Z1221⟩,⟨(R u104 (R u103 Z2006 103) 104),(R (R Z5702 u60 60) u124 124),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2792,Z6772,Z2792,Z2792⟩⟩,⟨⟨Z551,(R Z4042 u72 72),Z551,Z551⟩,⟨Z1381,Z5242,Z1381,Z1381⟩,⟨Z2231,Z5864,Z2231,Z2231⟩,⟨(R u106 Z2989 106),(R Z6958 u64 64),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u84 Z925 84),(R (R Z4412 u60 60) u124 124),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u29 Z1557 29),Z5458,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u104 Z2478 104),(R Z6232 u64 64),(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3304,(R Z7247 u64 64),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3595,Z7641,(R u65 Z65 65)⟩,⟨Z1137,(R (R Z4681 u60 60) u124 124),Z1137,Z1137⟩,⟨Z1838,(R (R Z5605 u60 60) u124 124),Z1838,Z1838⟩,⟨(R u84 Z2673 84),Z6664,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z321,Z3842,(R Z7826 u64 64),Z321⟩,⟨(R u29 Z1260 29),(R (R (R Z4835 u60 60) u72 72) u124 124),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u104 (R u103 Z2059 103) 104),(R (R Z5740 u60 60) u124 124),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R u103 Z2829 103),Z6819,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u12 Z574 12),Z4218,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1402,Z5266,Z1402,Z1402⟩,⟨(R u106 Z2269 106),Z5984,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3042,(R Z7033 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R u84 Z971 84),Z4466,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u93 Z1595 93),Z5497,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2511 113),Z6368,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3331,Z7343,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3642,(R Z7681 u64 64),(R u1 Z103 1)⟩,⟨Z1169,(R (R Z4710 u60 60) u124 124),Z1169,Z1169⟩,⟨Z1860,Z5645,Z1860,Z1860⟩,⟨Z2745,Z6719,Z2745,Z2745⟩⟩,⟨⟨Z365,Z3878,Z365,Z365⟩,⟨Z1318,(R Z4872 u72 72),Z1318,Z1318⟩,⟨(R u106 Z2164 106),(R (R Z5776 u60 60) u124 124),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u104 Z2869 104),Z6843,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R Z745 u16 16),Z4314,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u84 Z1441 84),Z5306,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2320 109),Z6080,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7118,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u84 Z1026 84),Z4515,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u80 Z1652 80),Z5521,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u49 Z2528 49),Z6451,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3392,Z7489,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,Z7552,(R u65 Z19 65)⟩,⟨(R u29 Z1056 29),Z4570,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u106 Z1755 106),Z5554,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2586 49),(R Z6529 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z194,Z3759,Z7725,Z194⟩,⟨Z1199,(R Z4774 u72 72),Z1199,Z1199⟩,⟨(R Z1950 u40 40),Z5675,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2777,Z6751,Z2777,Z2777⟩⟩,⟨⟨(R u78 Z502 78),(R Z4012 u72 72),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R Z1356 u94 94),(R (R Z5219 u60 60) u124 124),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2210,(R (R Z5814 u60 60) u124 124),Z2210,Z2210⟩,⟨(R u113 Z2928 113),(R Z6883 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4368,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1497 93),Z5439,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2421 109),Z6180,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3245,Z7203,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3547,Z7623,(R u1 Z36 1)⟩,⟨Z1118,Z4607,Z1118,Z1118⟩,⟨(R u103 Z1810 103),(R (R Z5584 u60 60) u124 124),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2626,Z6588,Z2626,Z2626⟩⟩,⟨⟨(R u78 Z281 78),Z3801,Z7777,(R u78 Z281 78)⟩,⟨Z1229,(R Z4812 u72 72),Z1229,Z1229⟩,⟨(R u104 (R u103 Z2010 103) 104),Z5707,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R Z2810 u39 39),Z6797,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z557,(R Z4047 u72 72),Z557,Z557⟩,⟨Z1385,Z5247,Z1385,Z1385⟩,⟨Z2236,Z5868,Z2236,Z2236⟩,⟨(R Z2994 u124 124),Z6973,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z936,Z4423,Z936,Z936⟩,⟨(R u29 Z1567 29),Z5463,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2490 49),Z6252,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3312 u124 124),Z7285,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,Z7648,(R u65 Z69 65)⟩,⟨(R Z1145 u94 94),Z4686,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1847,(R (R Z5614 u60 60) u124 124),Z1847,Z1847⟩,⟨(R u113 Z2708 113),Z6680,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3852,Z7833,(R Z326 u39 39)⟩,⟨Z1278,(R (R (R Z4846 u60 60) u72 72) u124 124),Z1278,Z1278⟩,⟨(R u104 Z2068 104),(R (R Z5744 u60 60) u124 124),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u103 Z2833 103),Z6825,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u12 Z581 12),Z4231,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1407,Z5280,Z1407,Z1407⟩,⟨(R u45 Z2297 45),Z6004,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3046 u124 124),Z7057,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z982,Z4477,Z982,Z982⟩,⟨Z1617,Z5501,Z1617,Z1617⟩,⟨(R u113 Z2515 113),Z6404,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3339,Z7348,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3649,Z7688,(R u65 Z117 65)⟩,⟨Z1173,Z4715,Z1173,Z1173⟩,⟨Z1864,Z5649,Z1864,Z1864⟩,⟨Z2750,(R Z6730 u64 64),Z2750,Z2750⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z3882,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1327,(R (R (R Z4891 u60 60) u72 72) u124 124),Z1327,Z1327⟩,⟨(R u106 Z2171 106),(R (R Z5780 u60 60) u124 124),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u104 Z2876 104),Z6851,(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨(R u80 Z755 80),Z4326,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1468 29),(R (R Z5310 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R Z6100 u64 64),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨(R Z3181 u64 64),Z7126,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u84 Z1030 84),Z4531,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5528,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),Z6468,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3399,Z7503,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,Z7567,(R u65 Z23 65)⟩,⟨(R u93 Z1077 93),Z4576,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1765,Z5572,Z1765,Z1765⟩,⟨(R u49 Z2590 49),Z6544,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3763,Z7734,(R u65 Z226 65)⟩,⟨Z1204,(R (R (R Z4781 u60 60) u72 72) u124 124),Z1204,Z1204⟩,⟨Z1957,Z5693,Z1957,Z1957⟩,⟨Z2781,Z6757,Z2781,Z2781⟩⟩,⟨⟨Z512,(R Z4026 u72 72),Z512,Z512⟩,⟨Z1362,Z5226,Z1362,Z1362⟩,⟨Z2217,Z5855,Z2217,Z2217⟩,⟨Z2942,Z6906,Z2942,Z2942⟩⟩,⟨⟨(R Z905 u20 20),Z4380,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1504 29),Z5443,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2435,Z6192,Z2435,Z2435⟩,⟨Z3260,Z7229,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3566,(R Z7631 u64 64),(R u1 Z41 1)⟩,⟨Z1122,(R (R Z4612 u60 60) u124 124),Z1122,Z1122⟩,⟨Z1821,Z5589,Z1821,Z1821⟩,⟨(R Z2651 u20 20),Z6632,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u78 Z291 78),Z3820,(R Z7786 u64 64),(R u78 Z291 78)⟩,⟨Z1236,(R Z4820 u72 72),Z1236,Z1236⟩,⟨(R u103 Z2015 103),Z5719,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2817,Z6803,Z2817,Z2817⟩⟩,⟨⟨(R Z561 u76 76),Z4196,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1391,Z5254,Z1391,Z1391⟩,⟨Z2240,(R (R Z5872 u60 60) u124 124),Z2240,Z2240⟩,⟨Z3015,Z6985,Z3015,Z3015⟩⟩,⟨⟨(R Z958 u20 20),Z4446,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1581 93),Z5472,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2497 49),Z6272,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3316 u124 124),Z7323,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3619,Z7657,(R u1 Z89 1)⟩,⟨Z1149,Z4695,Z1149,Z1149⟩,⟨(R u104 Z1851 104),Z5623,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2726 113),(R Z6688 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z343,Z3857,(R Z7841 u64 64),Z343⟩,⟨(R u93 Z1292 93),(R Z4853 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2083,Z5749,Z2083,Z2083⟩,⟨Z2844,Z6830,Z2844,Z2844⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z4242 u60 60) u124 124),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1411,Z5298,Z1411,Z1411⟩,⟨(R u45 Z2302 45),Z6020,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3050 u124 124),(R Z7094 u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u84 Z1018 84),Z4498,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5505,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),Z6424,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3353,(R Z7361 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3672,(R Z7696 u64 64),(R u65 Z128 65)⟩,⟨Z1179,(R (R Z4722 u60 60) u124 124),Z1179,Z1179⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5653,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2754,Z6736,Z2754,Z2754⟩⟩,⟨⟨Z429,(R Z3982 u72 72),Z429,Z429⟩,⟨Z1335,(R Z4899 u72 72),Z1335,Z1335⟩,⟨(R u106 Z2178 106),(R (R Z5787 u60 60) u124 124),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u104 Z2880 104),(R Z6855 u64 64),(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨(R u80 Z759 80),Z4345,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1472 29),Z5420,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2382,Z6124,Z2382,Z2382⟩,⟨(R Z3205 u110 110),(R Z7144 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u84 Z1034 84),Z4538,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5532,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2552 113),Z6484,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3434,Z7508,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3531,Z7578,(R u65 Z27 65)⟩,⟨Z1095,Z4584,Z1095,Z1095⟩,⟨(R Z1788 u39 39),Z5576,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2604 113),Z6560,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3769,(R Z7753 u64 64),(R u65 Z239 65)⟩,⟨Z1211,(R Z4800 u72 72),Z1211,Z1211⟩,⟨(R u104 Z1966 104),Z5698,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2785,Z6766,Z2785,Z2785⟩⟩,⟨⟨(R u12 Z519 12),(R Z4036 u72 72),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1370,(R (R Z5232 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2224,Z5859,Z2224,Z2224⟩,⟨(R (R Z2970 u42 42) u60 60),Z6925,(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨(R u84 Z921 84),Z4404,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1553,Z5449,Z1553,Z1553⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6212,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3293,Z7241,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3579,Z7637,(R u1 Z45 1)⟩,⟨Z1128,Z4618,Z1128,Z1128⟩,⟨Z1828,Z5596,Z1828,Z1828⟩,⟨(R u84 Z2661 84),Z6648,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z300,Z3826,(R Z7795 u64 64),Z300⟩,⟨(R u84 Z1245 84),(R Z4824 u72 72),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u103 Z2022 103),Z5723,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2822,Z6811,Z2822,Z2822⟩⟩,⟨⟨(R u12 Z567 12),Z4206,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1395,Z5262,Z1395,Z1395⟩,⟨(R u12 Z2249 12),Z5968,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3023 u60 60),Z7004,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u84 Z967 84),(R (R Z4459 u60 60) u124 124),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u93 Z1591 93),Z5479,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2507 113),Z6288,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3320,Z7336,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3635,Z7670,(R u1 Z99 1)⟩,⟨Z1158,(R (R Z4699 u60 60) u124 124),Z1158,Z1158⟩,⟨(R u104 Z1855 104),Z5641,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2737,Z6704,Z2737,Z2737⟩⟩,⟨⟨(R Z347 u72 72),Z3873,(R Z7847 u64 64),(R Z347 u72 72)⟩,⟨Z1307,(R Z4858 u72 72),Z1307,Z1307⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5756,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z6838 u64 64),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4247,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u12 Z1416 12),Z5302,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2306 45),Z6052,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7108,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u84 Z1022 84),(R (R Z4504 u60 60) u124 124),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u80 Z1640 80),Z5515,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2524 49),Z6440,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3375,(R Z7382 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z141,Z3716,Z7703,Z141⟩,⟨Z1187,(R (R Z4727 u60 60) u124 124),Z1187,Z1187⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5659,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2768,Z6741,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z447 65),(R Z3992 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1342,(R Z4903 u72 72),Z1342,Z1342⟩,⟨(R (R u106 Z2185 106) u110 110),Z5805,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨Z2884,(R Z6868 u64 64),Z2884,Z2884⟩⟩,⟨⟨(R u80 Z813 80),Z4354,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1476 29),(R (R Z5428 u60 60) u124 124),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2394 45),Z6144,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3211,Z7165,Z3211,Z3211⟩⟩,⟨⟨(R u84 Z1038 84),Z4546,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1734 u42 42),Z5538,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2556 113),Z6496,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3464,Z7517,Z3464,Z3464⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41029 ok41029)
