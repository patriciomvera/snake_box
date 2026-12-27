import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s38883 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375425) (lf 1108013062084804712) (lf 90117)) (node (lf 128104447402121) (lf 1116998271643877440) (lf 129753378816036) (lf 128104447402121)) (node (lf 44535120453701) (lf 9298122875837170237480) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912794663) (lf 1117004865827618892) (lf 6912794663) (lf 6912794663))) (node (node (lf 11342520455) (lf 3342711) (lf 8560226073697495678984) (lf 11342520455)) (node (lf 385065) (lf 123156241842260) (lf 8781713142954398154832) (lf 385065)) (node (lf 8707854109071898132620) (lf 9298122878036193493036) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203773485231) (lf 936833943771676680) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12013723795) (lf 783718697226534947) (lf 12349194254) (lf 12013723795)) (node (lf 135802505322663) (lf 8264925058224903012382) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568553951382) (lf 819754093865517108) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204444672215) (lf 738675560972320788) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1843359) (lf 95668451000366) (lf 7305649325995941199894) (lf 1843359)) (node (lf 4362592311) (lf 7527046293573482151976) (lf 4362592311) (lf 4362592311)) (node (lf 6375989279) (lf 9150548930943806783542) (lf 6375989279) (lf 6375989279)) (node (lf 3162371) (lf 1098969578946330662) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3342663) (lf 16375832692) (lf 1597587)) (node (lf 11745452171) (lf 963880282359513160) (lf 129753513033766) (lf 11745452171)) (node (lf 7047094345) (lf 7527082324569524437036) (lf 7047094345) (lf 7047094345)) (node (lf 7047028777) (lf 117653516222542) (lf 7047028777) (lf 7047028777))) (node (node (lf 5167489035) (lf 3506559) (lf 6051207673089068548108) (lf 5167489035)) (node (lf 1482805) (lf 1135024762163740739) (lf 1482805) (lf 1482805)) (node (lf 44535523156041) (lf 8264961095818015064110) (lf 44535523156041) (lf 44535523156041)) (node (lf 860241) (lf 666609718919331852) (lf 860241) (lf 860241))) (node (node (lf 12080816260) (lf 963877533915988008) (lf 7231799298206673846292) (lf 12080816260)) (node (lf 136901614280873) (lf 7379517371482252951582) (lf 136901614280873) (lf 136901614280873)) (node (lf 991317) (lf 7896107282434980642868) (lf 991317) (lf 991317)) (node (lf 9372063017957162926262) (lf 1107970730417373204) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 88255274414891845003001860) (lf 900818892459933748) (lf 1044936278686892054) (lf 88255274414891845003001860)) (node (lf 17114325175) (lf 9297942731852075089960) (lf 17114325175) (lf 17114325175)) (node (lf 843843) (lf 918839882334961728) (lf 843843) (lf 843843)) (node (lf 3326217) (lf 2056376) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000375941) (lf 3359067) (lf 7231799291609604079624) (lf 10000375941)) (node (lf 1062952877763674276) (lf 112155823800387) (lf 16376070260) (lf 1062952877763674276)) (node (lf 8560226109437932765320) (lf 7527136367765052981292) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 1117010363385823316) (lf 16040960235) (lf 16040960235))) (node (node (lf 43433863667727) (lf 819741998096760862) (lf 1062950676525318156) (lf 43433863667727)) (node (lf 134702859493557) (lf 1144052856904466556) (lf 134702859493557) (lf 134702859493557)) (node (lf 1728595) (lf 9371846805035894243374) (lf 1728595) (lf 1728595)) (node (lf 68727329300565) (lf 1071941932861472780) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 819742003734659206) (lf 900814488306286627) (lf 7231871355800711905300) (lf 819742003734659206)) (node (lf 1548443) (lf 7896107270340352737310) (lf 1548443) (lf 1548443)) (node (lf 2056415) (lf 1144013269855010868) (lf 2056415) (lf 2056415)) (node (lf 136905574121656) (lf 1107970730551590934) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 30239724216359) (lf 1144013272338382900) (lf 9076734915458884042774) (lf 30239724216359)) (node (lf 1663171) (lf 7527136365566029725736) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 1135012667535818816) (lf 1990819) (lf 1990819)) (node (lf 3359007) (lf 16845930564) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764917767) (lf 3408231) (lf 1062950676256882696) (lf 4764917767)) (node (lf 96218744414351) (lf 13086916686) (lf 130855037943876) (lf 96218744414351)) (node (lf 100344827939109294114947140) (lf 7896125292435443646508) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127590605) (lf 9372081019704308629600) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14026924173) (lf 963859941058854942) (lf 81373390077966) (lf 14026924173)) (node (lf 11437260579116744491030) (lf 6715389548831227346974) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1761367) (lf 1116988373153251374) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 891797947900542990) (lf 2023543) (lf 2023543))) (node (node (lf 156134677839884) (lf 1008913530458210348) (lf 8560181044298291658772) (lf 156134677839884)) (node (lf 532541) (lf 1008893184392724510) (lf 532541) (lf 532541)) (node (lf 8389369933) (lf 7896107283534492270646) (lf 8389369933) (lf 8389369933)) (node (lf 1139548161054572732) (lf 1107975678689460260) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1384489) (lf 1144014371850010678) (lf 1062950678135930916) (lf 1384489)) (node (lf 1026930679425286276) (lf 7896125290236420390952) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241445) (lf 1144024264971239496) (lf 15638241445) (lf 15638241445)) (node (lf 3326247) (lf 1062963869524000848) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 1071986464089030764) (lf 1138821)) (node (lf 128105521160329) (lf 1144019869408149568) (lf 1044936279760633894) (lf 128105521160329)) (node (lf 5436416071) (lf 9371954888128416448552) (lf 5436416071) (lf 5436416071)) (node (lf 15638257863) (lf 1008918473160163404) (lf 15638257863) (lf 15638257863))) (node (node (lf 110512261111941) (lf 3375485) (lf 8707908112678497615880) (lf 110512261111941)) (node (lf 532525) (lf 136347495596099) (lf 8781713156148537688168) (lf 532525)) (node (lf 61028331806791) (lf 9298276000423524368428) (lf 61028331806791) (lf 61028331806791)) (node (lf 131407344877742) (lf 1062934733338279944) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 172051) (lf 878300894658461736) (lf 8707745986390446866446) (lf 172051)) (node (lf 9076653869361651925142) (lf 6715425577628246376478) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510272597) (lf 9297978767246163886132) (lf 6510272597) (lf 6510272597)) (node (lf 136905775308983) (lf 1130511268542185492) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 303139) (lf 1008901984982138926) (lf 9076536757075279380502) (lf 303139)) (node (lf 4228309039) (lf 8264916056523206393896) (lf 4228309039) (lf 4228309039)) (node (lf 15101321375) (lf 9298167919530025418806) (lf 15101321375) (lf 15101321375)) (node (lf 3227907) (lf 107764488822852) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409359877) (lf 3490125) (lf 7674476113383164837896) (lf 1409359877)) (node (lf 1417261) (lf 1117002669690388552) (lf 1044942878038360132) (lf 1417261)) (node (lf 114912455614661) (lf 8264952087519248678956) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835899593) (lf 139646433132622) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9887797121270128132100) (lf 756694358199435294) (lf 6125057699778824273932) (lf 9887797121270128132100)) (node (lf 11363464594523139899412) (lf 1117015860944044099) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 5436465225) (lf 7379562416274619760686) (lf 5436465225) (lf 5436465225)) (node (lf 16577896691) (lf 1130493675819008012) (lf 16577896691) (lf 16577896691))) (node (node (lf 3691241495) (lf 1116985077504344104) (lf 8781325800401094754324) (lf 3691241495)) (node (lf 1116994424628740264) (lf 7896026205547059920926) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 778333) (lf 918833285667848244) (lf 778333) (lf 778333)) (node (lf 8121147509) (lf 747682760361295894) (lf 8121147509) (lf 8121147509))) (node (node (lf 125905692598437) (lf 98966985932852) (lf 12349259798) (lf 125905692598437)) (node (lf 9371810785588483047582) (lf 810740297540993064) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1925349) (lf 9150503900445091135552) (lf 1925349) (lf 1925349)) (node (lf 3162383) (lf 1130517868833275972) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221666949) (lf 3490139) (lf 828752500516749320) (lf 13221666949)) (node (lf 1062952877763625100) (lf 1008918477656555596) (lf 8707755023276515573828) (lf 1062952877763625100)) (node (lf 5302231115) (lf 8265006130714777223212) (lf 5302231115) (lf 5302231115)) (node (lf 16040943787) (lf 1135030259721961556) (lf 16040943787) (lf 16040943787))) (node (node (lf 9961593105864873598986) (lf 900809546275553310) (lf 107761535320076) (lf 9961593105864873598986)) (node (lf 103915996881045) (lf 6715371534432717832222) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134419) (lf 8265060175009817395246) (lf 14430134419) (lf 14430134419)) (node (lf 136905641320629) (lf 1107970729880502284) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 963870386419851398) (lf 918828892922937388) (lf 882806691967041556) (lf 963870386419851398)) (node (lf 1564827) (lf 9371846796239801221150) (lf 1564827) (lf 1564827)) (node (lf 1728667) (lf 9150593965840568942644) (lf 1728667) (lf 1728667)) (node (lf 1007731) (lf 16845553686) (lf 1007731) (lf 1007731))) (node (node (lf 88859811120685952352403462) (lf 900827140072210486) (lf 129752439291926) (lf 88859811120685952352403462)) (node (lf 97926681115943860034904130) (lf 8265006128515753967656) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852597349) (lf 9298122889031309770816) (lf 7852597349) (lf 7852597349)) (node (lf 3490079) (lf 1130531063107223622) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208302727) (lf 3391851) (lf 7674728314962298044424) (lf 11208302727)) (node (lf 131404458746023) (lf 123151745400899) (lf 9002947965552190685254) (lf 131404458746023)) (node (lf 130305886871749) (lf 963864884029276204) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413930598604) (lf 698134917183275016) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1155209) (lf 1008913529518686238) (lf 8781325797102559870990) (lf 1155209)) (node (lf 11437512784544503480342) (lf 774706002963824670) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 65426781003847) (lf 9150548926545760272430) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440148023) (lf 1044920335231418382) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1279072875734794252) (lf 1135014320024813612) (lf 9002947938064399990804) (lf 1279072875734794252)) (node (lf 8389107765) (lf 8265105202209998159902) (lf 8389107765) (lf 8389107765)) (node (lf 16980386013) (lf 7896125297933001785398) (lf 16980386013) (lf 16980386013)) (node (lf 14093884496544902529118) (lf 138001058676774) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2751782921) (lf 900827140743299136) (lf 9076680879959936892964) (lf 2751782921)) (node (lf 98530627489893313900199942) (lf 9371864816135868874792) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443547845) (lf 1135017065582329928) (lf 16443547845) (lf 16443547845)) (node (lf 3391797) (lf 1098992668690514000) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 15838961772) (lf 1138823)) (node (lf 1044936279962468488) (lf 918844280247222339) (lf 7674728331454972461094) (lf 1044936279962468488)) (node (lf 4899528713) (lf 783720898397323308) (lf 4899528713) (lf 4899528713)) (node (lf 16040911015) (lf 8265105227498765598796) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885787659) (lf 3473789) (lf 130851011411976) (lf 2885787659)) (node (lf 3691421747) (lf 138551552344148) (lf 134156257230956) (lf 3691421747)) (node (lf 61028197556239) (lf 810743596075876398) (lf 61028197556239) (lf 61028197556239)) (node (lf 7449976937) (lf 1098963530357309448) (lf 7449976937) (lf 7449976937))) (node (node (lf 5704687637) (lf 900812295390167080) (lf 8560226076996030562318) (lf 5704687637)) (node (lf 106115288719541) (lf 810734799580200990) (lf 106115288719541) (lf 106115288719541)) (node (lf 8120967255) (lf 864790090139303988) (lf 8120967255) (lf 8120967255)) (node (lf 140204310323415) (lf 936830094608564244) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1351843) (lf 1135002774548742190) (lf 7305658333195195957270) (lf 1351843)) (node (lf 8523341871) (lf 7084333443002902364200) (lf 8523341871) (lf 8523341871)) (node (lf 1843297) (lf 7527172407557188288576) (lf 1843297) (lf 1843297)) (node (lf 3482023) (lf 138002669437008) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483134469) (lf 3457359) (lf 828743704423596040) (lf 2483134469)) (node (lf 7315234829) (lf 1135017070347386952) (lf 13289062470) (lf 7315234829)) (node (lf 114912455614601) (lf 7084369473998944649260) (lf 114912455614601) (lf 114912455614601)) (node (lf 1117020816129425608) (lf 1144031961552699470) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 13758472325) (lf 878296495940796446) (lf 8560027917512914272268) (lf 13758472325)) (node (lf 101716973740197) (lf 1135030264486920288) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223437) (lf 8265006131814288850990) (lf 6510223437) (lf 6510223437)) (node (lf 9224480056519836713138) (lf 138001058463756) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 47832447049751) (lf 1144006675268616232) (lf 7231862348601457147924) (lf 47832447049751)) (node (lf 499763) (lf 7527136360068471586846) (lf 499763) (lf 499763)) (node (lf 12765696389844770111562) (lf 98961684283444) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 136905775554745) (lf 1130511268676403222) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 125906229502117) (lf 963877534721294388) (lf 8781532967083465801750) (lf 125906229502117)) (node (lf 12953559225) (lf 9297969753449839362088) (lf 12953559225) (lf 12953559225)) (node (lf 1925351) (lf 963875879145553984) (lf 1925351) (lf 1925351)) (node (lf 3408153) (lf 1071964473856475204) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1006706695) (lf 3408225) (lf 828753600028393480) (lf 1006706695)) (node (lf 4228243495) (lf 1135019267223158860) (lf 8560226106682844512324) (lf 4228243495)) (node (lf 15772246155) (lf 7527172396562072010796) (lf 15772246155) (lf 15772246155)) (node (lf 7315693645) (lf 9150593984532266614870) (lf 7315693645) (lf 7315693645))) (node (node (lf 10671480967) (lf 918821190502998046) (lf 8707800028486463782924) (lf 10671480967)) (node (lf 9002857885867424759972) (lf 756691604051656734) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5704933397) (lf 95663149400110) (lf 5704933397) (lf 5704933397)) (node (lf 136905641205941) (lf 698139315632504846) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 188425) (lf 107213927071788) (lf 1071957876316946452) (lf 188425)) (node (lf 2056371) (lf 8265060166213724373022) (lf 2056371) (lf 2056371)) (node (lf 1810525) (lf 9372080995515052818484) (lf 1810525) (lf 1810525)) (node (lf 2056435) (lf 882795697320525860) (lf 2056435) (lf 2056435))) (node (node (lf 127005875314855) (lf 963870386754863158) (lf 828753601907441700) (lf 127005875314855)) (node (lf 97926681115943859833552900) (lf 900812290088566824) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 9371954901322555981888) (lf 7315693637) (lf 7315693637)) (node (lf 3227941) (lf 1130534361642156102) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355835527) (lf 3457393) (lf 9002893888271801679880) (lf 13355835527)) (node (lf 1071952929991475342) (lf 138549404860494) (lf 127556637229126) (lf 1071952929991475342)) (node (lf 114912724033677) (lf 1144008871808450604) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298226494919463764140) (lf 747682759421771784) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 114358739894408) (lf 1134996726899245086) (lf 7231862345302922264590) (lf 114358739894408)) (node (lf 105015777091735) (lf 9297933719155262193694) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804116164807) (lf 9298167915131978907694) (lf 135804116164807) (lf 135804116164807)) (node (lf 69826975031351) (lf 1130534357884059662) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1288081174635470870) (lf 819750800632234030) (lf 127553281785876) (lf 1288081174635470870)) (node (lf 12953559221) (lf 9150593953745941037086) (lf 12953559221) (lf 12953559221)) (node (lf 6510338135) (lf 963870381587415094) (lf 6510338135) (lf 6510338135)) (node (lf 115457101795695841518534718) (lf 936839992360697894) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 7046766629) (lf 105564055699520) (lf 8781541981979301953572) (lf 7046766629)) (node (lf 118210990497927) (lf 1116985074618318888) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449944167) (lf 9298122893429356281928) (lf 7449944167) (lf 7449944167)) (node (lf 3408183) (lf 13959913552) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204363) (lf 3211591) (lf 1108016360619688046) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 109956397858883) (lf 8560226090190170095654) (lf 90068884478223274941366282)) (node (lf 44535120437257) (lf 9297942734051098345516) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266164902) (lf 9298167931624653324364) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476787339) (lf 3383707) (lf 5534689831825006821388) (lf 11476787339)) (node (lf 12282388627) (lf 1008923970718318659) (lf 12282388627) (lf 12282388627)) (node (lf 100948774286038799349235726) (lf 7527091332868290822190) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 909393) (lf 16845438984) (lf 909393) (lf 909393))) (node (node (lf 10000416900) (lf 92364211552291) (lf 130851414065166) (lf 10000416900)) (node (lf 136902151184567) (lf 9150395795362336374814) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510256201) (lf 9298023803242437673012) (lf 6510256201) (lf 6510256201)) (node (lf 9372063017957968363734) (lf 1130533258775068692) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1351717) (lf 1144021519413788718) (lf 9076545764274534137878) (lf 1351717)) (node (lf 12953575583) (lf 783718699776720936) (lf 12953575583) (lf 12953575583)) (node (lf 123709958095056) (lf 8265042170506912530496) (lf 123709958095056) (lf 123709958095056)) (node (lf 3178761) (lf 130854233006190) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9463472261) (lf 3342675) (lf 8559955857719852957704) (lf 9463472261)) (node (lf 130304812884133) (lf 112161125417036) (lf 1062977067757174888) (lf 130304812884133)) (node (lf 128106595131529) (lf 9150404810258172526636) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117020816129196200) (lf 1135043453861691470) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1171471) (lf 810737553727979550) (lf 9076536751577721241612) (lf 1171471)) (node (lf 134702322573477) (lf 1135043456478969976) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027432137) (lf 900815588220796974) (lf 14027432137) (lf 14027432137)) (node (lf 68727329415221) (lf 936833944040112140) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 100615985488007) (lf 819749701120606252) (lf 9002749779680795328532) (lf 100615985488007)) (node (lf 11585104751533025017898) (lf 8265006123018195828766) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 2056413) (lf 1135006070466002996) (lf 2056413) (lf 2056413)) (node (lf 1121531563521933496) (lf 1044920335768289302) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8412490009117514285188) (lf 1008913530995081268) (lf 8781541974282720559126) (lf 8412490009117514285188)) (node (lf 614467) (lf 819747496795750440) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 1144019866924728384) (lf 1990891) (lf 1990891)) (node (lf 3440925) (lf 1107993270875504708) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1543626759) (lf 3162467) (lf 91268592222216) (lf 1543626759)) (node (lf 25841409253391) (lf 1144026463994478659) (lf 8781695121958818873412) (lf 25841409253391)) (node (lf 59928820162629) (lf 9298059827641410191404) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792233005) (lf 9372062999808240975958) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 96217938911367) (lf 107212987547678) (lf 129751768203276) (lf 96217938911367)) (node (lf 9002857885867424645268) (lf 9150341752166807830558) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5704818709) (lf 1135002771931119662) (lf 5704818709) (lf 5704818709)) (node (lf 1135043461982863540) (lf 1130494775464869902) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1269907) (lf 963877534184423468) (lf 7674728321559367811092) (lf 1269907)) (node (lf 9224227824150015983770) (lf 963857187447881758) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 794717) (lf 7896071254737473241142) (lf 794717) (lf 794717)) (node (lf 14020088513050138345532) (lf 1044925283906158628) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 8486322024707362447522) (lf 1008913531129298998) (lf 91270471270436) (lf 8486322024707362447522)) (node (lf 125907840311429) (lf 9298059825442386935848) (lf 125907840311429) (lf 125907840311429)) (node (lf 6778560549) (lf 8265060189303468556360) (lf 6778560549) (lf 6778560549)) (node (lf 3211559) (lf 16845946950) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7305658333200028598407) (lf 3342709) (lf 8560181037701221892104) (lf 7305658333200028598407)) (node (lf 3154485289) (lf 139651063988302) (lf 8707908152260916215888) (lf 3154485289)) (node (lf 130305886822541) (lf 1135001672419541036) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735119) (lf 882790748243132424) (lf 8523735119) (lf 8523735119))) (node (node (lf 5570207763) (lf 1144001175226966046) (lf 9002749776382260445198) (lf 5570207763)) (node (lf 100617327796375) (lf 7527055295275178770462) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068439) (lf 9372080992216517935150) (lf 135804653068439) (lf 135804653068439)) (node (lf 140204444672243) (lf 10403037198) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 12819095703) (lf 900815587818102830) (lf 134150351650836) (lf 12819095703)) (node (lf 16980091061) (lf 9372062969021915398174) (lf 16980091061) (lf 16980091061)) (node (lf 6376054863) (lf 1008906378532257846) (lf 6376054863) (lf 6376054863)) (node (lf 1148555360443678910) (lf 1062940781927301158) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 92919941079177) (lf 963877535526600768) (lf 114360215797796) (lf 92919941079177)) (node (lf 1035937878814244998) (lf 1008898681950863400) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927751) (lf 9372081006510169096264) (lf 7449927751) (lf 7449927751)) (node (lf 3391803) (lf 1071984265065775208) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 90119) (lf 3408193) (lf 1130538761970434152) (lf 90119)) (node (lf 101716168319113) (lf 1135012670153392192) (lf 130852890460196) (lf 101716168319113)) (node (lf 4899528773) (lf 9371909852132142661672) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563847118569510) (lf 1135019264605536332) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 13490004103) (lf 3449251) (lf 8707800026287440527368) (lf 13490004103)) (node (lf 532527) (lf 123151745450051) (lf 129756331606096) (lf 532527)) (node (lf 8707854107422429315212) (lf 9150593961442522431532) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203773452463) (lf 1130517864806744072) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161207443) (lf 783718705078321192) (lf 7305793436785970806798) (lf 14161207443)) (node (lf 135801968320663) (lf 9150368773764572102686) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108003719927611542) (lf 7896026217641687826484) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140204444672183) (lf 747682760227078164) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1843393) (lf 107214061289518) (lf 8560027923010472411158) (lf 1843393)) (node (lf 4362592303) (lf 774711500119310376) (lf 4362592303) (lf 4362592303)) (node (lf 8523603999) (lf 9298122883533751631926) (lf 8523603999) (lf 8523603999)) (node (lf 3187075) (lf 1107976778201088038) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 3375437) (lf 16846323828) (lf 7158066364012550996100)) (node (lf 15772016811) (lf 963880284506996808) (lf 130853024677926) (lf 15772016811)) (node (lf 5436416009) (lf 810742496161595436) (lf 5436416009) (lf 5436416009)) (node (lf 108807751456828358694338600) (lf 123151745450062) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3020005381) (lf 3539327) (lf 828744804203675660) (lf 3020005381)) (node (lf 64324987412517) (lf 1144031964036055126) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750412365) (lf 9150404811357684154414) (lf 53331750412365) (lf 53331750412365)) (node (lf 1657385143260479568) (lf 1130484879725854732) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1237015) (lf 1008898681950502947) (lf 7305586274501646270484) (lf 1237015)) (node (lf 136902151184553) (lf 7527091324072197799966) (lf 136902151184553) (lf 136902151184553)) (node (lf 794697) (lf 8265042163909842763828) (lf 794697) (lf 794697)) (node (lf 9372058511608756486326) (lf 1130538756333289492) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 88255274414894044026257412) (lf 900827139937992756) (lf 1062950677196406806) (lf 88255274414894044026257412)) (node (lf 12819226783) (lf 9371729708147047514152) (lf 12819226783) (lf 12819226783)) (node (lf 843811) (lf 918839882737614912) (lf 843811) (lf 843811)) (node (lf 3178765) (lf 891820488761327684) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074117765) (lf 3391835) (lf 7305586267904576503816) (lf 11074117765)) (node (lf 1062944631225090188) (lf 112163272949836) (lf 16510287990) (lf 1062944631225090188)) (node (lf 1044945627757707400) (lf 864785691690139692) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726091) (lf 1135024762163740756) (lf 15906726091) (lf 15906726091))) (node (node (lf 9961448981879698046982) (lf 864780749256523806) (lf 12349177868) (lf 9961448981879698046982)) (node (lf 101716973625493) (lf 6346436652957855711262) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839167571) (lf 918829986730311726) (lf 5839167571) (lf 5839167571)) (node (lf 68727329169461) (lf 1130534357749841932) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 963857191810515078) (lf 900814494413422636) (lf 7674593213570546450452) (lf 963857191810515078)) (node (lf 2056381) (lf 8265042151815214858270) (lf 2056381) (lf 2056381)) (node (lf 1826971) (lf 8265105214304626065460) (lf 1826971) (lf 1826971)) (node (lf 2056315) (lf 1130538756467507222) (lf 2056315) (lf 2056315))) (node (node (lf 88858040197222780681601030) (lf 1144021519816441908) (lf 114359276273686) (lf 88858040197222780681601030)) (node (lf 1728707) (lf 864783492666884136) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 1144019866924777536) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408159) (lf 936857584546742342) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4765048839) (lf 3178857) (lf 1071957875511640072) (lf 4765048839)) (node (lf 131403384971431) (lf 117658683621454) (lf 135253084520516) (lf 131403384971431)) (node (lf 100344237589254090412032012) (lf 8265060173910305767468) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127590573) (lf 90170356359204) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1171593) (lf 963877533244899358) (lf 6051207674188580175886) (lf 1171593)) (node (lf 11437512784544503578662) (lf 7084324430306089467934) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7986667591) (lf 1135002771931168814) (lf 7986667591) (lf 7986667591)) (node (lf 69827109511283) (lf 1130512367651176462) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 156136825323532) (lf 1116987276527599660) (lf 108861583835156) (lf 156136825323532)) (node (lf 8389140541) (lf 1116979577060229150) (lf 8389140541) (lf 8389140541)) (node (lf 761933) (lf 8265042165009354391606) (lf 761933) (lf 761933)) (node (lf 1139548160517701820) (lf 11007123492) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 2751782949) (lf 1144021519950659638) (lf 12349374500) (lf 2751782949)) (node (lf 1026932878448541828) (lf 8265060171711282511912) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443613413) (lf 963880277192114248) (lf 16443613413) (lf 16443613413)) (node (lf 3162411) (lf 1130533262801600592) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1130534364192292972) (lf 1204357)) (node (lf 828755251310133384) (lf 1144019866924638272) (lf 1062950678270148646) (lf 828755251310133384)) (node (lf 57729796874311) (lf 9298275998224501112872) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 1117004865827668044) (lf 15638257831) (lf 15638257831))) (node (node (lf 13490266249) (lf 3391869) (lf 8781695088973470040072) (lf 13490266249)) (node (lf 532521) (lf 136352529055828) (lf 129757942218856) (lf 532521)) (node (lf 44535523106831) (lf 9372062976718496792620) (lf 44535523106831) (lf 44535523106831)) (node (lf 139654017663150) (lf 1130533257969762312) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 5704425491) (lf 819747502097350696) (lf 107761669537806) (lf 5704425491)) (node (lf 9076626847213796245654) (lf 7084360459103108497438) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120885333) (lf 9371765743541136310324) (lf 8120885333) (lf 8120885333)) (node (lf 140204310421719) (lf 891797948303196180) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 319523) (lf 1008901980485607470) (lf 90170020102166) (lf 319523)) (node (lf 4228309023) (lf 9297933724652820332584) (lf 4228309023) (lf 4228309023)) (node (lf 17114587351) (lf 9371954895824997842998) (lf 17114587351) (lf 17114587351)) (node (lf 3293443) (lf 108864000450630) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483101701) (lf 3539277) (lf 7231763262812585050120) (lf 2483101701)) (node (lf 3020251173) (lf 1117002671837872200) (lf 1062957276547874884) (lf 3020251173)) (node (lf 128106595147973) (lf 9150395803058917769260) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835899561) (lf 1008923970718318670) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11610988683) (lf 878294296917508126) (lf 828752500785184780) (lf 11610988683)) (node (lf 11363716799950764785700) (lf 1117015865977405536) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 6510223439) (lf 864786791201767470) (lf 6510223439) (lf 6510223439)) (node (lf 16443662547) (lf 747682759690207244) (lf 16443662547) (lf 16443662547))) (node (node (lf 5838725143) (lf 1134999476013858856) (lf 82473304375316) (lf 5838725143)) (node (lf 1116998273120780456) (lf 8264961087021922041886) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 761931) (lf 7896125296833490157620) (lf 761931) (lf 761931)) (node (lf 8121147497) (lf 101165472858134) (lf 8121147497) (lf 8121147497))) (node (node (lf 99517145063557) (lf 98961684193332) (lf 7305793441184017317910) (lf 99517145063557)) (node (lf 1581121) (lf 7896017203845363302440) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 9298077853035035983936) (lf 1990885) (lf 1990885)) (node (lf 3211535) (lf 1044942876092203076) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221798021) (lf 3539291) (lf 7231862342004387381256) (lf 13221798021)) (node (lf 1433647) (lf 1008918473160097859) (lf 8781541999571487998020) (lf 1433647)) (node (lf 7181279307) (lf 9150449846254446313516) (lf 7181279307) (lf 7181279307)) (node (lf 9224444023324234301610) (lf 1144037459110920276) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9961593105864873598982) (lf 900806791725080606) (lf 7674737324360576057356) (lf 9961593105864873598982)) (node (lf 134702859460773) (lf 7084306415907579953182) (lf 134702859460773) (lf 134702859460773)) (node (lf 1089988771729391762) (lf 9150503890549486485550) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139104664576181) (lf 1130538755796418572) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7896026205551422750854) (lf 918841537910636588) (lf 891813891221798932) (lf 7896026205551422750854)) (node (lf 2056383) (lf 918821190637289502) (lf 2056383) (lf 2056383)) (node (lf 2056395) (lf 9298167918430513791028) (lf 2056395) (lf 2056395)) (node (lf 1007723) (lf 747687708499165220) (lf 1007723) (lf 1007723))) (node (node (lf 100617059377319) (lf 918834390481076278) (lf 9003083047152732979222) (lf 100617059377319)) (node (lf 97926090784102505085681668) (lf 9298023796645367906344) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047258181) (lf 9371909865326282195008) (lf 7047258181) (lf 7047258181)) (node (lf 3522847) (lf 1062958374113345606) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355786375) (lf 3285391) (lf 8560172030501967134728) (lf 13355786375)) (node (lf 131403384938639) (lf 123158389325902) (lf 114362497499206) (lf 131403384938639)) (node (lf 112713566560397) (lf 1008900880974069804) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413930598572) (lf 698139315229851656) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14026907785) (lf 1116982328389730334) (lf 82472901722126) (lf 14026907785)) (node (lf 101717107957927) (lf 7895981169550786134046) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426781003799) (lf 9298122879135705120814) (lf 65426781003799) (lf 65426781003799)) (node (lf 69826975260759) (lf 1062934733740933134) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1302559) (lf 1144008874291871788) (lf 114359142055956) (lf 1302559)) (node (lf 499757) (lf 9150548917749667250206) (lf 499757) (lf 499757)) (node (lf 16980353229) (lf 8265060179407863906358) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544902529086) (lf 882796796832153638) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 7046766631) (lf 918839888039215168) (lf 107763145932836) (lf 7046766631)) (node (lf 98531217785703672605851654) (lf 92364614516776) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547813) (lf 1144024264971288648) (lf 16443547813) (lf 16443547813)) (node (lf 3424565) (lf 1130537660848177232) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 16846258284) (lf 1204359)) (node (lf 1044936279962452104) (lf 918844288233209928) (lf 8560172046994641551398) (lf 1044936279962452104)) (node (lf 57729259986953) (lf 783720898799976492) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 9150548943038434689100) (lf 16577781959) (lf 16577781959))) (node (node (lf 9597722763) (lf 3506557) (lf 134149546344456) (lf 9597722763)) (node (lf 12282405043) (lf 139648916504660) (lf 135255768875116) (lf 12282405043)) (node (lf 52232104501263) (lf 7896017207143898185774) (lf 52232104501263) (lf 52232104501263)) (node (lf 7449976913) (lf 1130537656016338952) (lf 7449976913) (lf 7449976913))) (node (node (lf 3556941829) (lf 918826688060915747) (lf 114358739402766) (lf 3556941829)) (node (lf 101717107974313) (lf 810734799982854174) (lf 101717107974313) (lf 101717107974313)) (node (lf 794711) (lf 7896071253637961613364) (lf 794711) (lf 794711)) (node (lf 140204310323383) (lf 1130517865612050452) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1368227) (lf 1135002771931029550) (lf 7674593214670058078230) (lf 1368227)) (node (lf 8523341855) (lf 7379481348182792060968) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457348688) (lf 900825483825446976) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3514795) (lf 127555698122856) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630618117) (lf 3539279) (lf 7231790284410349322248) (lf 4630618117)) (node (lf 59926403915789) (lf 1144024267454660680) (lf 1044949475108126800) (lf 59926403915789)) (node (lf 128106595147913) (lf 819749695416352812) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117020816129425576) (lf 1117015860944044110) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 13758734477) (lf 783715955963707422) (lf 8707601870102859120652) (lf 13758734477)) (node (lf 101716973740181) (lf 1144037461594194016) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510223433) (lf 9298023799943902789678) (lf 6510223433) (lf 6510223433)) (node (lf 2007157) (lf 882790748511567884) (lf 2007157) (lf 2007157))) (node (node (lf 100615985488019) (lf 783720904101576748) (lf 7305649324896429572116) (lf 100615985488019)) (node (lf 516147) (lf 864777995108745246) (lf 516147) (lf 516147)) (node (lf 1827037) (lf 963869282075787316) (lf 1827037) (lf 1827037)) (node (lf 136905775456441) (lf 891797948437413910) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 125905692565637) (lf 1008905279020367907) (lf 107762206408726) (lf 125905692565637)) (node (lf 106115624304824) (lf 9371756729744811786280) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990887) (lf 1008911876090347584) (lf 1990887) (lf 1990887)) (node (lf 3424537) (lf 1130534361507938372) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1543577607) (lf 3490145) (lf 7231871349203642138632) (lf 1543577607)) (node (lf 3154436111) (lf 1135019264605519939) (lf 9002947964452679057476) (lf 3154436111)) (node (lf 1053954476615417994) (lf 900814488709169196) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8389501005) (lf 9298167937122211463254) (lf 8389501005) (lf 8389501005))) (node (node (lf 11745222791) (lf 918841536971112478) (lf 8781587004781436207116) (lf 11745222791)) (node (lf 9002857885867424759956) (lf 756691604454309918) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135158341) (lf 963865983540903982) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664461493) (lf 698140415144149006) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 172041) (lf 94568939421740) (lf 1107986673335975956) (lf 172041)) (node (lf 1400987) (lf 9150503881753393463326) (lf 1400987) (lf 1400987)) (node (lf 6510321749) (lf 7379562420672666271798) (lf 6510321749) (lf 6510321749)) (node (lf 2056427) (lf 891802896575283236) (lf 2056427) (lf 2056427))) (node (node (lf 100617059360903) (lf 963877534855512118) (lf 7231871364596804927524) (lf 100617059360903)) (node (lf 125907840344261) (lf 7896107275837910876200) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693605) (lf 9298276011418640646208) (lf 7315693605) (lf 7315693605)) (node (lf 3309861) (lf 1130537660177088582) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208417415) (lf 3482023) (lf 9076680864566774104072) (lf 11208417415)) (node (lf 1071961176664260750) (lf 138546787237955) (lf 129755660517446) (lf 1071961176664260750)) (node (lf 130306155323533) (lf 963864884029325356) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135037413527748780) (lf 1130494775062216712) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1204243) (lf 1134993975838007326) (lf 7305649321597894688782) (lf 1204243)) (node (lf 101717107859607) (lf 9371720695450234617886) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 9371954891426951331886) (lf 118211661586583) (lf 118211661586583)) (node (lf 113039213253971786519461942) (lf 1098963530759962638) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 1288081174635470862) (lf 864786796906020910) (lf 9003074038853966594068) (lf 1288081174635470862)) (node (lf 12953559213) (lf 9298167906335885885470) (lf 12953559213) (lf 12953559213)) (node (lf 6510338127) (lf 1008906378532208694) (lf 6510338127) (lf 6510338127)) (node (lf 140204310388959) (lf 1130517866820010022) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 57727112224777) (lf 105558753960000) (lf 9002902910864219226148) (lf 57727112224777)) (node (lf 127008023044231) (lf 1134999473396236328) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986815079) (lf 9150593976835685220424) (lf 7986815079) (lf 7986815079)) (node (lf 3424567) (lf 16846028880) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335435) (lf 3227975) (lf 1130538762373087342) (lf 1335435)) (node (lf 11745468587) (lf 109964249645128) (lf 9076734924254977064998) (lf 11745468587)) (node (lf 7047028805) (lf 6715425585324827770924) (lf 7047028805) (lf 7047028805)) (node (lf 1908841) (lf 9371954907919625748556) (lf 1908841) (lf 1908841))) (node (node (lf 7453250302387237781643) (lf 3408255) (lf 6051198665889813790732) (lf 7453250302387237781643)) (node (lf 16308953267) (lf 1008923977362178134) (lf 16308953267) (lf 16308953267)) (node (lf 100949364644900102929465358) (lf 819750794927980590) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315726417) (lf 698136016963354636) (lf 7315726417) (lf 7315726417))) (node (node (lf 12080816274) (lf 107213658636328) (lf 6051207677487115059220) (lf 12080816274)) (node (lf 136901614297257) (lf 9297969747952281223198) (lf 136901614297257) (lf 136901614297257)) (node (lf 8120967253) (lf 9371810779537410097204) (lf 8120967253) (lf 8120967253)) (node (lf 9372063017957968363702) (lf 1071941933398343700) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 29140078370853) (lf 819754099167117364) (lf 91269531746326) (lf 29140078370853)) (node (lf 17114341567) (lf 7895990182247599030312) (lf 17114341567) (lf 17114341567)) (node (lf 843877) (lf 9150485886046581620800) (lf 843877) (lf 843877)) (node (lf 3211529) (lf 138004682702958) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000343173) (lf 3391829) (lf 81372987424776) (lf 10000343173)) (node (lf 130303739076749) (lf 112155421147203) (lf 15570763880) (lf 130303739076749)) (node (lf 128107132035209) (lf 9297978762848117375020) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117020815994978472) (lf 1144050653250650190) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 25840603750411) (lf 810734798842003486) (lf 90169349013516) (lf 25840603750411)) (node (lf 134702322573461) (lf 1144050655733727352) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101206733) (lf 900815588623450158) (lf 15101206733) (lf 15101206733)) (node (lf 68727597867093) (lf 1044920335097200652) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 118208171532423) (lf 819749694678155308) (lf 9076536755975767752724) (lf 118208171532423)) (node (lf 1564861) (lf 9298023791147809767454) (lf 1564861) (lf 1564861)) (node (lf 1810587) (lf 1144013269854961716) (lf 1810587) (lf 1810587)) (node (lf 136905708437688) (lf 1071941933532561430) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 8412526037914533249156) (lf 1116991674574110772) (lf 108861718052886) (lf 8412526037914533249156)) (node (lf 680003) (lf 7896026211044618059816) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 963875879145603136) (lf 1925315) (lf 1925315)) (node (lf 3473693) (lf 1130538759554515012) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617368583) (lf 3195235) (lf 882806691161735176) (lf 2617368583)) (node (lf 61026049810471) (lf 1144026468625399884) (lf 9076843027138708570180) (lf 61026049810471)) (node (lf 44535388872717) (lf 9371846803936382615596) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639757) (lf 9372081014206750490710) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 783713206178758790) (lf 89620801552414) (lf 6051198666989325418510) (lf 783713206178758790)) (node (lf 1499191) (lf 9297915704756752678942) (lf 1499191) (lf 1499191)) (node (lf 7852433429) (lf 1144009971320078382) (lf 7852433429) (lf 7852433429)) (node (lf 1117027414004498612) (lf 101165472792590) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1269899) (lf 1008900880973791267) (lf 8560172037099036901396) (lf 1269899)) (node (lf 1548349) (lf 1008893184392675358) (lf 1548349) (lf 1548349)) (node (lf 6241820749) (lf 8265006136212335362102) (lf 6241820749) (lf 6241820749)) (node (lf 114852565098911132447113276) (lf 1062939682415673380) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8486285992611741450374) (lf 1116992774085738550) (lf 882806693040783396) (lf 8486285992611741450374)) (node (lf 1026932878649893058) (lf 9371846801737359360040) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15906709733) (lf 9298077857433082495048) (lf 15906709733) (lf 15906709733)) (node (lf 3227943) (lf 1044949473161969744) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122313) (lf 3162487) (lf 8707754990291166740488) (lf 1122313)) (node (lf 4362461229) (lf 117658683621460) (lf 8781695128555888640080) (lf 4362461229)) (node (lf 8707854109071898132676) (lf 1144008871808499756) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735087) (lf 1130511267736879112) (lf 8523735087) (lf 8523735087))) (node (node (lf 10134659219) (lf 1144021518340046878) (lf 9076536752677232869390) (lf 10134659219)) (node (lf 135801968418983) (lf 783713201815928862) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116066455) (lf 7084369478396991160372) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775538391) (lf 16845488142) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 12819095695) (lf 900827139535339566) (lf 6125057705276382412822) (lf 12819095695)) (node (lf 16980091053) (lf 9372080983420424912926) (lf 16980091053) (lf 16980091053)) (node (lf 8523604055) (lf 1116992771199762486) (lf 8523604055) (lf 8523604055)) (node (lf 1148555360443547838) (lf 1130533259983028262) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 128104447402149) (lf 1008911880586788928) (lf 8781695104366632828964) (lf 128104447402149)) (node (lf 8486466154191170060422) (lf 1116985074618368040) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927719) (lf 112155823816780) (lf 7449927719) (lf 7449927719)) (node (lf 3506491) (lf 1130534363923857512) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 15570526312) (lf 77978150488493595035746308)) (node (lf 128105521160357) (lf 1135012667535679552) (lf 882806693175001126) (lf 128105521160357)) (node (lf 57729259987013) (lf 9150593959243499175976) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 1144026463994495052) (lf 16040927463) (lf 16040927463))) (node (node (lf 11342520453) (lf 3187075) (lf 9002947931467330224136) (lf 11342520453)) (node (lf 4362444841) (lf 123158389325908) (lf 130855843250256) (lf 4362444841)) (node (lf 8707854109071898083468) (lf 9298167914032467279916) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139654017663206) (lf 1044920334828765192) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 7748434236364146507923) (lf 878297596123529256) (lf 7674728318260832927758) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 9297942726354516951070) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553853078) (lf 8264961099116549947444) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775440087) (lf 101165472841748) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 15033958558) (lf 95668451049518) (lf 8707601875600417259542) (lf 15033958558)) (node (lf 4362592287) (lf 774711500521963560) (lf 4362592287) (lf 4362592287)) (node (lf 15101321431) (lf 9371909859828724056118) (lf 15101321431) (lf 15101321431)) (node (lf 3195139) (lf 11141341222) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1089541) (lf 3391821) (lf 16510050422) (lf 1089541)) (node (lf 15771984011) (lf 1008916274136809507) (lf 891820490707484740) (lf 15771984011)) (node (lf 57729796874249) (lf 810742496564248620) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835915977) (lf 136347495596110) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5167489029) (lf 13086867491) (lf 8559964867118130970636) (lf 5167489029)) (node (lf 64324987412501) (lf 1144031961552699459) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436465229) (lf 9297978763947629002798) (lf 5436465229) (lf 5436465229)) (node (lf 7986913395) (lf 698140415009931276) (lf 7986913395) (lf 7986913395))) (node (node (lf 2080563219) (lf 1008898686447255592) (lf 7674521155976508391444) (lf 2080563219)) (node (lf 864792845495992488) (lf 819741998834958366) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 991329) (lf 9298059832039456702516) (lf 991329) (lf 991329)) (node (lf 2039929) (lf 16845537300) (lf 2039929) (lf 2039929))) (node (node (lf 99517413531813) (lf 918833290969448500) (lf 1071957876451164182) (lf 99517413531813)) (node (lf 17114325167) (lf 7084360464600666636328) (lf 17114325167) (lf 17114325167)) (node (lf 106994141370981130044981282) (lf 7896125303430559924288) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195149) (lf 1130512371275055172) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221601413) (lf 3440987) (lf 7674521149379438624776) (lf 13221601413)) (node (lf 1062952877763674252) (lf 963882476215304259) (lf 7674737355146901635140) (lf 1062952877763674252)) (node (lf 1044949476249747592) (lf 864785692092792876) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906726059) (lf 1144031961552699476) (lf 15906726059) (lf 15906726059))) (node (node (lf 9961593097067773902854) (lf 864777994370547742) (lf 7674728317161321299980) (lf 9961593097067773902854)) (node (lf 134702591025317) (lf 6420223629252828135454) (lf 134702591025317) (lf 134702591025317)) (node (lf 102158438002440724053245970) (lf 918829987132964910) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434528969722038816768052) (lf 1098963530625744908) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 963870386419851410) (lf 900814488306475052) (lf 8560036929110215540756) (lf 963870386419851410)) (node (lf 1564851) (lf 9150485867354883948574) (lf 1564851) (lf 1564851)) (node (lf 1728715) (lf 9150548929844295155764) (lf 1728715) (lf 1728715)) (node (lf 1024123) (lf 10403102742) (lf 1024123) (lf 1024123))) (node (node (lf 88859811084653856798556166) (lf 864791194952532022) (lf 8781695096670051434518) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 864783493069537320) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 8265105220901695832128) (lf 1876069) (lf 1876069)) (node (lf 3440927) (lf 1130517868967493702) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9597689991) (lf 3211625) (lf 12349145096) (lf 9597689991)) (node (lf 131403384971407) (lf 117653516173379) (lf 8560226107782356140102) (lf 131403384971407)) (node (lf 100344827939109294114947084) (lf 9150503889449974857772) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307497500845) (lf 129752774959212) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14026924169) (lf 1008895937332641822) (lf 6124994650483552600078) (lf 14026924169)) (node (lf 11437512784544503578646) (lf 7379472335485979164702) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5839052823) (lf 1144009971320127534) (lf 5839052823) (lf 5839052823)) (node (lf 69827109511255) (lf 936833944174329870) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 156136825651220) (lf 1135001675037114412) (lf 8560226080294565445652) (lf 156136825651220)) (node (lf 4094074925) (lf 1134993975838146590) (lf 4094074925) (lf 4094074925)) (node (lf 1024093) (lf 9371846809433940754486) (lf 1024093) (lf 1024093)) (node (lf 9335178535360133824700) (lf 16845668388) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 22542605918217) (lf 900825483422728227) (lf 7305793448880598712356) (lf 22542605918217)) (node (lf 1630279) (lf 9150503887250951602216) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 1008916274136907848) (lf 15906676933) (lf 15906676933)) (node (lf 3244337) (lf 1071971070926241872) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 1099008061853302892) (lf 1335429)) (node (lf 1044936279962468516) (lf 1144021520621748288) (lf 12349390886) (lf 1044936279962468516)) (node (lf 44535120453641) (lf 9372080988917983051816) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577847527) (lf 1135019264605585484) (lf 16577847527) (lf 16577847527))) (node (node (lf 900812293645844612) (lf 3416479) (lf 127552476479496) (lf 900812293645844612)) (node (lf 1369129474180087848) (lf 138549404860500) (lf 130857453863016) (lf 1369129474180087848)) (node (lf 52232238784527) (lf 9372080991117006307372) (lf 52232238784527) (lf 52232238784527)) (node (lf 139654017630382) (lf 1071941932593037320) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 434197) (lf 878301994170105896) (lf 7674737325460087685134) (lf 434197)) (node (lf 9076653869361651826838) (lf 7379508364282998194206) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 712789) (lf 7379562419573154644020) (lf 712789) (lf 712789)) (node (lf 140204310421687) (lf 1130512368053829652) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 352291) (lf 1008913530592428078) (lf 828753600967917590) (lf 352291)) (node (lf 8523341879) (lf 6641611585233067819048) (lf 8523341879) (lf 8523341879)) (node (lf 14967038111) (lf 9298276005921082507318) (lf 14967038111) (lf 14967038111)) (node (lf 3326211) (lf 138001998348358) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630585349) (lf 3359055) (lf 78074452492296) (lf 4630585349)) (node (lf 3020201997) (lf 1135017068199903304) (lf 13154844740) (lf 3020201997)) (node (lf 110514274869385) (lf 9297969755648862617644) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108474212521) (lf 1117010363385823310) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13758472331) (lf 774708756708950046) (lf 7231862344203410636812) (lf 13758472331)) (node (lf 11363716799950764785684) (lf 1135030262339436640) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 53331750395977) (lf 864786791604420654) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880275) (lf 1130494775330652172) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838921751) (lf 1134999473396146216) (lf 6125057704176870785044) (lf 5838921751)) (node (lf 1116998273120764072) (lf 9297978755151535980574) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 778315) (lf 8265060178308352278580) (lf 778315) (lf 778315)) (node (lf 8121131113) (lf 138001058545686) (lf 8121131113) (lf 8121131113))) (node (node (lf 125906229469349) (lf 107214463991860) (lf 7674728322658879438870) (lf 125906229469349)) (node (lf 175926223028284) (lf 8264952085320225423400) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876163) (lf 9371864829330008408128) (lf 1876163) (lf 1876163)) (node (lf 3244303) (lf 1062957274601717828) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7231862348606289805445) (lf 3318163) (lf 7305649318299359805448) (lf 7231862348606289805445)) (node (lf 3154468903) (lf 1008918479804039244) (lf 9002902928456405270596) (lf 3154468903)) (node (lf 15772262603) (lf 9298023798844391161900) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 1144050653250650196) (lf 1941613) (lf 1941613))) (node (node (lf 10671480971) (lf 900827138461597726) (lf 108861046964236) (lf 10671480971)) (node (lf 134702322458773) (lf 7379454321087469649950) (lf 134702322458773) (lf 134702322458773)) (node (lf 5704933445) (lf 9298077843139431333934) (lf 5704933445) (lf 5704933445)) (node (lf 139104933028069) (lf 10403020812) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1543675913) (lf 94568939372588) (lf 936849887495585812) (lf 1543675913)) (node (lf 1466539) (lf 918821191039942686) (lf 1466539) (lf 1466539)) (node (lf 1663131) (lf 9371954894725486215220) (lf 1663131) (lf 1663131)) (node (lf 2072827) (lf 101166076878884) (lf 2072827) (lf 2072827))) (node (node (lf 96218610196615) (lf 100066497560630) (lf 130851950936086) (lf 96218610196615)) (node (lf 97926681079912863791333380) (lf 7527172394363048755240) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 9150593972437638709312) (lf 7047258149) (lf 7047258149)) (node (lf 3178789) (lf 1130533262130511942) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10134610055) (lf 3375473) (lf 8707745983091911983112) (lf 10134610055)) (node (lf 855780147877691534) (lf 136347495546947) (lf 8707908146763358076998) (lf 855780147877691534)) (node (lf 130305886871693) (lf 1116987273641574444) (lf 130305886871693) (lf 130305886871693)) (node (lf 1067481769849749676) (lf 698140414741495816) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1712269) (lf 1116979577060089886) (lf 6125057700878335901710) (lf 1712269)) (node (lf 101717107957911) (lf 8264916051025648255006) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426780905495) (lf 9371909855430677545006) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975260727) (lf 1130533258372415502) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1288063580368977934) (lf 810743601377476654) (lf 8781695095570539806740) (lf 1288063580368977934)) (node (lf 8389107757) (lf 9298122870339612098590) (lf 8389107757) (lf 8389107757)) (node (lf 138553499295948) (lf 9150503894947532996662) (lf 138553499295948) (lf 138553499295948)) (node (lf 14093884496544902398014) (lf 891803996086911014) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 57727112241161) (lf 105564055650368) (lf 8560181053094384680996) (lf 57727112241161)) (node (lf 98531217821732469624815622) (lf 963862685006020648) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369543845) (lf 8265105225299742343240) (lf 15369543845) (lf 15369543845)) (node (lf 3522869) (lf 1107999867945271376) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335431) (lf 3342661) (lf 1099009161364930670) (lf 1335431)) (node (lf 1400875) (lf 109956397858851) (lf 107763280150566) (lf 1400875)) (node (lf 5436416069) (lf 7895990184446622285868) (lf 5436416069) (lf 5436416069)) (node (lf 16577781927) (lf 9371909871923351961676) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476770955) (lf 3539325) (lf 6051171644292049518604) (lf 11476770955)) (node (lf 12148170899) (lf 139646433132611) (lf 135255903092846) (lf 12148170899)) (node (lf 61028197523471) (lf 8264952088618760306734) (lf 61028197523471) (lf 61028197523471)) (node (lf 909421) (lf 1107970729612066824) (lf 909421) (lf 909421))) (node (node (lf 5704687637) (lf 918826693899681832) (lf 127552879132686) (lf 5704687637)) (node (lf 136901614297269) (lf 7896017198347805163550) (lf 136901614297269) (lf 136901614297269)) (node (lf 712777) (lf 8265006135112823734324) (lf 712777) (lf 712777)) (node (lf 140204310192311) (lf 1044920335634071572) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1400995) (lf 1135014320159031342) (lf 8707610882799672016918) (lf 1400995)) (node (lf 12953575607) (lf 7527055300772736909352) (lf 12953575607) (lf 12953575607)) (node (lf 15101321425) (lf 900825484228100160) (lf 15101321425) (lf 15101321425)) (node (lf 3547567) (lf 129754721378412) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3178833) (lf 7305577260705321746440) (lf 4630683653)) (node (lf 130303739125925) (lf 1144024264971190339) (lf 1062963873617641552) (lf 130303739125925)) (node (lf 128107132035269) (lf 7896026213243641315372) (lf 128107132035269) (lf 128107132035269)) (node (lf 1049465172316979368) (lf 1135030259721961550) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112711552835717) (lf 783713201077731358) (lf 8781388846397831544844) (lf 112711552835717)) (node (lf 134702591025331) (lf 1144037459110920259) (lf 134702591025331) (lf 134702591025331)) (node (lf 12396644407632502292552) (lf 9371810776238875213870) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 66528306159701) (lf 891797947766325260) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 118208171532435) (lf 878297596391964716) (lf 8560027921910960783380) (lf 118208171532435)) (node (lf 1007679) (lf 864777995511398430) (lf 1007679) (lf 1007679)) (node (lf 1810643) (lf 1008905279020580916) (lf 1810643) (lf 1810643)) (node (lf 136905641238713) (lf 936833944711200790) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6641602578041397330052) (lf 1008905283517022260) (lf 7674737329858134196246) (lf 6641602578041397330052)) (node (lf 565315) (lf 7084369471799921393704) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 1116998268757852224) (lf 1892547) (lf 1892547)) (node (lf 3375389) (lf 1098986071620747332) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617319431) (lf 3514795) (lf 7305658325498614562824) (lf 2617319431)) (node (lf 7449468967) (lf 1135019269370642508) (lf 114362363281476) (lf 7449468967)) (node (lf 1679437) (lf 900814489111822380) (lf 1679437) (lf 1679437)) (node (lf 8389500973) (lf 9371954913417183887446) (lf 8389500973) (lf 8389500973))) (node (node (lf 11745353871) (lf 89620801503262) (lf 114358605185036) (lf 11745353871)) (node (lf 9002839869819446395028) (lf 7895963155152276619294) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6241820741) (lf 1008901980485697582) (lf 6241820741) (lf 6241820741)) (node (lf 1135043461982863588) (lf 738675560569667598) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 153933104447496) (lf 107213927120940) (lf 12349243412) (lf 153933104447496)) (node (lf 2056363) (lf 9298077834343338311710) (lf 2056363) (lf 2056363)) (node (lf 6510321741) (lf 7527136373262611120182) (lf 6510321741) (lf 6510321741)) (node (lf 2072701) (lf 891802894427799588) (lf 2072701) (lf 2072701))) (node (node (lf 127005875364007) (lf 1008906383028650038) (lf 7305658340891777351716) (lf 127005875364007)) (node (lf 112713432342661) (lf 8265042157312772997160) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564549) (lf 9372081002112122585152) (lf 7852564549) (lf 7852564549)) (node (lf 3326245) (lf 1107994370387132486) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355901063) (lf 3195253) (lf 107761266884616) (lf 13355901063)) (node (lf 1071961176664227982) (lf 138551552344142) (lf 130855172161606) (lf 1071961176664227982)) (node (lf 130306960629957) (lf 1008900880974118956) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 101165472743432) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 1135014319085289502) (lf 8560027918612425900046) (lf 1543675923)) (node (lf 135802102669479) (lf 7084333437505344225310) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068487) (lf 9298276001523035996206) (lf 135804653068487) (lf 135804653068487)) (node (lf 113038991888536552793096246) (lf 1107970730014720014) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10551960982613777367054) (lf 900815587817930787) (lf 129752305074196) (lf 10551960982613777367054)) (node (lf 16980123837) (lf 9371954882630858309662) (lf 16980123837) (lf 16980123837)) (node (lf 8523620447) (lf 1135007169977630774) (lf 8523620447) (lf 8523620447)) (node (lf 140204310388927) (lf 1044926383417786406) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 7046766601) (lf 107215269298240) (lf 9076689887159191650340) (lf 7046766601)) (node (lf 1035945575462789314) (lf 1144006672785195048) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274567) (lf 9298167929425630068808) (lf 7047274567) (lf 7047274567)) (node (lf 3506487) (lf 1062977065811017832) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597579) (lf 3260743) (lf 15973179502) (lf 1597579)) (node (lf 11611234443) (lf 109962102210632) (lf 114360350015526) (lf 11611234443)) (node (lf 4899512329) (lf 7084360466799689891884) (lf 4899512329) (lf 4899512329)) (node (lf 8121032777) (lf 9372062994310682837068) (lf 8121032777) (lf 8121032777))) (node (node (lf 1155085) (lf 3441023) (lf 828743704692031500) (lf 1155085)) (node (lf 16308920467) (lf 1117010366271782998) (lf 16308920467) (lf 16308920467)) (node (lf 100949364644899552838074382) (lf 819750795330633774) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 893033) (lf 1130481581190922252) (lf 893033) (lf 893033))) (node (node (lf 98966046916740) (lf 92369916166184) (lf 6124994653782087483412) (lf 98966046916740)) (node (lf 106115288703145) (lf 9371756724247253647390) (lf 106115288703145) (lf 106115288703145)) (node (lf 794709) (lf 7527172400960118521908) (lf 794709) (lf 794709)) (node (lf 9372063017957968232630) (lf 1130534358286712852) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 88253503491431971867082756) (lf 878301994975412276) (lf 882806692101259286) (lf 88253503491431971867082756)) (node (lf 12819292335) (lf 8264925063722461151272) (lf 12819292335) (lf 12819292335)) (node (lf 827427) (lf 9298059838636526469184) (lf 827427) (lf 827427)) (node (lf 3227913) (lf 134152767889524) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074084997) (lf 3539285) (lf 6124994647185017716744) (lf 11074084997)) (node (lf 130304812884109) (lf 112163272900684) (lf 15839199340) (lf 130304812884109)) (node (lf 1044949476249747652) (lf 9371765739143089799212) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449976939) (lf 1144052852273938510) (lf 7449976939) (lf 7449976939))) (node (node (lf 43432789794827) (lf 878300893987373086) (lf 882806691430170636) (lf 43432789794827)) (node (lf 103916265447589) (lf 1144052854756982908) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101206729) (lf 8265042160611307880494) (lf 15101206729) (lf 15101206729)) (node (lf 68727597867061) (lf 1130531059214909452) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 118209782210711) (lf 878301994438541356) (lf 90169885884436) (lf 118209782210711)) (node (lf 1548467) (lf 900806792127774750) (lf 1548467) (lf 1548467)) (node (lf 1827027) (lf 1008905279020630068) (lf 1827027) (lf 1827027)) (node (lf 1121531563521933496) (lf 1130534358420930582) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8412526040113556504708) (lf 1135006073083625524) (lf 8560226081394077073430) (lf 8412526040113556504708)) (node (lf 1614019) (lf 8264961092519480180776) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 1008911876090396736) (lf 1925283) (lf 1925283)) (node (lf 3490077) (lf 13154607172) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764852231) (lf 3260771) (lf 936849886690279432) (lf 4764852231)) (node (lf 34637770711055) (lf 10939433038) (lf 127556503011396) (lf 34637770711055)) (node (lf 59928820162573) (lf 918828887218683948) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639725) (lf 9298276029010826690656) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9597722761) (lf 86867056287774) (lf 828743704826249230) (lf 9597722761)) (node (lf 30239992635415) (lf 6420241643651337650206) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327135043605) (lf 963865983540953134) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041812513980596) (lf 882790748645785614) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 4093812749) (lf 1008900885470511148) (lf 8707745989688981749780) (lf 4093812749)) (node (lf 4362575925) (lf 1116979577060179998) (lf 4362575925) (lf 4362575925)) (node (lf 8389369941) (lf 9298023804341949300790) (lf 8389369941) (lf 8389369941)) (node (lf 1139548161054703836) (lf 1071946881670430756) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8486322021408760414342) (lf 1135007172595253302) (lf 891813892295540772) (lf 8486322021408760414342)) (node (lf 918844288368394372) (lf 918826688195428392) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16443580645) (lf 9371864833728054919240) (lf 16443580645) (lf 16443580645)) (node (lf 3260711) (lf 1130531063778312272) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4899282953) (lf 3252619) (lf 9002902895471056437256) (lf 4899282953)) (node (lf 385069) (lf 117653516222531) (lf 9076843033735778336848) (lf 385069)) (node (lf 8117504253868195217548) (lf 8265105209906579554348) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449731119) (lf 891797947497889800) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013707411) (lf 774711505823563816) (lf 90169483231246) (lf 12013707411)) (node (lf 135801968418967) (lf 783713202218582046) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108007568553951430) (lf 7379517383576880857140) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775538359) (lf 698140415546802196) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 8191210140077751713934) (lf 918829992434565166) (lf 828752501456273430) (lf 8191210140077751713934)) (node (lf 1135012671898681516) (lf 6420241649148895789096) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6376054815) (lf 1144014369366638646) (lf 6376054815) (lf 6376054815)) (node (lf 1148555359906676926) (lf 1071947981182058534) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 101716168335497) (lf 1008911876090257472) (lf 9076843009546522525732) (lf 101716168335497)) (node (lf 1035945575395639430) (lf 1134999473396285480) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798663) (lf 963882476215320652) (lf 7986798663) (lf 7986798663)) (node (lf 3522875) (lf 1099005862830047336) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 1106053) (lf 3506497) (lf 16846225512) (lf 1106053)) (node (lf 128104447385737) (lf 1135014321366990912) (lf 936849888703545382) (lf 128104447385737)) (node (lf 40136939708425) (lf 9298167911833444024360) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 963882476215369804) (lf 16577798375) (lf 16577798375))) (node (node (lf 13490004101) (lf 3219847) (lf 114358336749576) (lf 13490004101)) (node (lf 368681) (lf 136350381572180) (lf 134154378182736) (lf 368681)) (node (lf 44535523139599) (lf 9371954890327439704108) (lf 44535523139599) (lf 44535523139599)) (node (lf 1144045712696983726) (lf 1130531058946473992) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1220629) (lf 810740302842593320) (lf 8560172033800502018062) (lf 1220629)) (node (lf 9076653869361651925158) (lf 9371729702649489375262) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 9150404814656219037748) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775440055) (lf 882790749048438804) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1335331) (lf 963865988708352046) (lf 8781388851895389683734) (lf 1335331)) (node (lf 8523358271) (lf 7895981175048344272936) (lf 8523358271) (lf 8523358271)) (node (lf 17114603743) (lf 9150593966940080570422) (lf 17114603743) (lf 17114603743)) (node (lf 3219847) (lf 16845684774) (lf 3219847) (lf 3219847)))) (node (node (node (lf 872488965) (lf 3457357) (lf 16846340214) (lf 872488965)) (node (lf 8633859947400709554314) (lf 1008916280780783688) (lf 936856486981271620) (lf 8633859947400709554314)) (node (lf 7047028745) (lf 7896017206044386557996) (lf 7047028745) (lf 7047028745)) (node (lf 136904835915945) (lf 138546787287118) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5167751181) (lf 136350381572163) (lf 82472767504396) (lf 5167751181)) (node (lf 64324987297813) (lf 1144031966183538774) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750412361) (lf 9371765740242601426990) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986896979) (lf 738675560435449868) (lf 7986896979) (lf 7986896979))) (node (node (lf 3691175955) (lf 1008913530189774888) (lf 8559964871516177481748) (lf 3691175955)) (node (lf 1116998273120780468) (lf 819741999237611550) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 991305) (lf 9371846808334429126708) (lf 991305) (lf 991305)) (node (lf 66528440393833) (lf 738675561106538518) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 95119098552453) (lf 98966985883700) (lf 1107986673470193686) (lf 95119098552453)) (node (lf 17114325151) (lf 7527082322370501181480) (lf 17114325151) (lf 17114325151)) (node (lf 1892581) (lf 8265060184905422045248) (lf 1892581) (lf 1892581)) (node (lf 3244301) (lf 936856485035114564) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074183301) (lf 3473755) (lf 82472499068936) (lf 11074183301)) (node (lf 8707709974640019669132) (lf 963882483530252364) (lf 8560181070686570725444) (lf 8707709974640019669132)) (node (lf 1044949476249731208) (lf 7896071249239915102252) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040943819) (lf 1117015860944044116) (lf 16040943819) (lf 16040943819))) (node (node (lf 9961593105863866925062) (lf 878307491057238046) (lf 8560172032700990390284) (lf 9961593105863866925062)) (node (lf 134702591025301) (lf 6641584558137745408030) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309215443) (lf 7896125293534955274286) (lf 16309215443) (lf 16309215443)) (node (lf 139104933028083) (lf 1130537656284774412) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 963870385950048390) (lf 900827139401121836) (lf 9002758786880050085908) (lf 963870385950048390)) (node (lf 1564843) (lf 9298059819944828796958) (lf 1564843) (lf 1564843)) (node (lf 2056403) (lf 9298122882434240004148) (lf 2056403) (lf 2056403)) (node (lf 1040507) (lf 10067337238) (lf 1040507) (lf 1040507))) (node (node (lf 88859811120682653817520134) (lf 900819991971561526) (lf 127553416003606) (lf 88859811120682653817520134)) (node (lf 46734412161093) (lf 7896071247040891846696) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315726437) (lf 9150548936441364922432) (lf 7315726437) (lf 7315726437)) (node (lf 3473695) (lf 1044943975603830854) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10134560903) (lf 3309929) (lf 7305793433487435923464) (lf 10134560903)) (node (lf 105015105872015) (lf 117660831105102) (lf 8707800060372300988486) (lf 105015105872015)) (node (lf 100344827939107644646129676) (lf 9371864818334892130348) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127393965) (lf 130852286586990) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1712271) (lf 1008893184392585246) (lf 828744804337893390) (lf 1712271)) (node (lf 11437512780695877238806) (lf 7527046288075924013086) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 7986667543) (lf 8265105211006091182126) (lf 7986667543) (lf 7986667543)) (node (lf 69827109511223) (lf 1130517865209397262) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 156136825651212) (lf 1135001672419401772) (lf 8781587009179482718228) (lf 156136825651212)) (node (lf 499765) (lf 1144001175227105310) (lf 499765) (lf 499765)) (node (lf 15101305037) (lf 918834384776822838) (lf 15101305037) (lf 15101305037)) (node (lf 2089087) (lf 101166211096614) (lf 2089087) (lf 2089087))) (node (node (lf 57727112241189) (lf 900825483422752832) (lf 8560172045895129923620) (lf 57727112241189)) (node (lf 47834058006599) (lf 9298077839840896450600) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676901) (lf 1117002666804412488) (lf 15906676901) (lf 15906676901)) (node (lf 3375413) (lf 1130534362313244752) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 1130537662727225452) (lf 1597573)) (node (lf 1044928033423917192) (lf 918844280247222307) (lf 7305793449980110340134) (lf 1044928033423917192)) (node (lf 7047028807) (lf 7379481350381815316524) (lf 7047028807) (lf 7047028807)) (node (lf 16040911047) (lf 1144026463994544204) (lf 16040911047) (lf 16040911047))) (node (node (lf 1006739467) (lf 3441021) (lf 129751499767816) (lf 1006739467)) (node (lf 1466419) (lf 138546787287107) (lf 130857722298476) (lf 1466419)) (node (lf 61028331806735) (lf 7379508373079091216430) (lf 61028331806735) (lf 61028331806735)) (node (lf 1144045712696983726) (lf 1130534357481406472) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 696341) (lf 864783498371137576) (lf 108861181181966) (lf 696341)) (node (lf 9076653868811560468630) (lf 7527082316872943042590) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510272585) (lf 864790089736650804) (lf 6510272585) (lf 6510272585)) (node (lf 135805995245751) (lf 936833944576983060) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 417827) (lf 1116988376039227438) (lf 7231871356900223533078) (lf 417827)) (node (lf 4228243487) (lf 6715398561528040243240) (lf 4228243487) (lf 4228243487)) (node (lf 17114587295) (lf 9372062982216054931510) (lf 17114587295) (lf 17114587295)) (node (lf 3350935) (lf 114361558589520) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3408207) (lf 6124985639985762959368) (lf 1409392645)) (node (lf 7315234853) (lf 1135017065582231619) (lf 936857586492899398) (lf 7315234853)) (node (lf 128107132035271) (lf 9371756731943835041836) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835670185) (lf 1135024762163740750) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 11610988677) (lf 774706001822973982) (lf 7305649320498383061004) (lf 11610988677)) (node (lf 11363716799950764670996) (lf 1135030259721961539) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 5436448841) (lf 7896071250339426730030) (lf 5436448841) (lf 5436448841)) (node (lf 16577880243) (lf 101165472776204) (lf 16577880243) (lf 16577880243))) (node (node (lf 30238650327059) (lf 1135014319756378152) (lf 828752501322055700) (lf 30238650327059)) (node (lf 516157) (lf 7379562407478526738462) (lf 516157) (lf 516157)) (node (lf 1007711) (lf 9371864822732938641460) (lf 1007711) (lf 1007711)) (node (lf 136905775554793) (lf 882790749182656534) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 99517413499013) (lf 963869287243235380) (lf 8560172038198548529174) (lf 99517413499013)) (node (lf 12953575609) (lf 9150395800859894513704) (lf 12953575609) (lf 12953575609)) (node (lf 1876131) (lf 105558754050112) (lf 1876131) (lf 1876131)) (node (lf 3375385) (lf 1130533261996294212) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1105927) (lf 3375457) (lf 90169080578056) (lf 1105927)) (node (lf 3154468879) (lf 1117004870861127756) (lf 108864805060676) (lf 3154468879)) (node (lf 13758980235) (lf 9371810775139363586092) (lf 13758980235) (lf 13758980235)) (node (lf 8389501035) (lf 1144052852273938516) (lf 8389501035) (lf 8389501035))) (node (node (lf 11745222795) (lf 918823944785068062) (lf 8560226075896518934540) (lf 11745222795)) (node (lf 6936804533563976614036) (lf 7527028273677414498334) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7852433491) (lf 9371864819434403758126) (lf 7852433491) (lf 7852433491)) (node (lf 139104933028021) (lf 16845471756) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 188437) (lf 94563235029036) (lf 1062950677062189076) (lf 188437)) (node (lf 1466523) (lf 7896125284738862252062) (lf 1466523) (lf 1466523)) (node (lf 9224371956932425629850) (lf 9298276004821570879540) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089211) (lf 138001058660388) (lf 2089211) (lf 2089211))) (node (node (lf 127005338443943) (lf 100061195821110) (lf 134150485868566) (lf 127005338443943)) (node (lf 97926681115941660810297348) (lf 900812289685913640) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 9298167925027583557696) (lf 7852630117) (lf 7852630117)) (node (lf 3195173) (lf 1071965573368102982) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208351879) (lf 3408241) (lf 8781532959386884407304) (lf 11208351879)) (node (lf 1071961176664260774) (lf 136352529055822) (lf 8781695123058330501190) (lf 1071961176664260774)) (node (lf 130306155323589) (lf 1135001672419491884) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413930401964) (lf 738675560167014408) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1712265) (lf 1116999920575774750) (lf 828752500919402510) (lf 1712265)) (node (lf 105015777091751) (lf 9150359766565317345310) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038389123694614) (lf 9150593962542034059310) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 69826975162455) (lf 1071941932995690510) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1288081172555022350) (lf 878300895061114926) (lf 9003056024455457079316) (lf 1288081172555022350)) (node (lf 1024061) (lf 9371909846634584522782) (lf 1024061) (lf 1024061)) (node (lf 1826911) (lf 9371864823832450269238) (lf 1826911) (lf 1826911)) (node (lf 14093884496544365527102) (lf 1130512369261789222) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 2751766537) (lf 105558351306816) (lf 8707755005684329529380) (lf 2751766537)) (node (lf 127008023060679) (lf 1008898681950814248) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 9150548940839411433544) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 1130538760359821392) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597575) (lf 3162439) (lf 1130537662861443182) (lf 1597575)) (node (lf 3154485291) (lf 109962102161480) (lf 7674737338654227218470) (lf 3154485291)) (node (lf 57729796874309) (lf 8264925065921484406828) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 9150593979034708475980) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624254603) (lf 3359103) (lf 78074720927756) (lf 13624254603)) (node (lf 16308936883) (lf 139651063988308) (lf 16308936883) (lf 16308936883)) (node (lf 100949364644900102929465414) (lf 7084369475098456277038) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 909417) (lf 10402988040) (lf 909417) (lf 909417))) (node (node (lf 98966046916740) (lf 918841537642201128) (lf 129751902421006) (lf 98966046916740)) (node (lf 106115288719529) (lf 8264952079822667284510) (lf 106115288719529) (lf 106115288719529)) (node (lf 991319) (lf 9150449850652492824628) (lf 991319) (lf 991319)) (node (lf 135805189939383) (lf 1062934734143586324) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1466531) (lf 1144009973803499566) (lf 8781397859094644441110) (lf 1466531)) (node (lf 12953575599) (lf 783718699374067752) (lf 12953575599) (lf 12953575599)) (node (lf 15101305041) (lf 7896107289032050409536) (lf 15101305041) (lf 15101305041)) (node (lf 3383707) (lf 138004548485228) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630814725) (lf 3244369) (lf 7674512142180183867400) (lf 4630814725)) (node (lf 103915460010125) (lf 1144024269602144328) (lf 13960151120) (lf 103915460010125)) (node (lf 114912455598217) (lf 8264961094718503436332) (lf 114912455598217) (lf 114912455598217)) (node (lf 9150634525732254580904) (lf 1144037459110920270) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 918828891447050372) (lf 878297595452440606) (lf 9002749775282748817420) (lf 918828891447050372)) (node (lf 99517816152213) (lf 1144037463741677664) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085556937) (lf 7527172397661583638574) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727329415253) (lf 1130512367516958732) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 118209782145171) (lf 810742501865848876) (lf 8707601874500905631764) (lf 118209782145171)) (node (lf 417835) (lf 7896071241543333707806) (lf 417835) (lf 417835)) (node (lf 1810635) (lf 1116991671688085556) (lf 1810635) (lf 1810635)) (node (lf 136905708437736) (lf 1130517865746268182) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 8412526040113757855906) (lf 1008905279020490804) (lf 8560181045397803286550) (lf 8412526040113757855906)) (node (lf 581699) (lf 7527091329569755938856) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 1135012667535769664) (lf 1892515) (lf 1892515)) (node (lf 3391773) (lf 1130537660042870852) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764803079) (lf 3539297) (lf 7674593206973476683784) (lf 4764803079)) (node (lf 7449468943) (lf 1144026466477916236) (lf 8707908145663846449220) (lf 7449468943)) (node (lf 42336231399437) (lf 8265042159511796252716) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315497005) (lf 9298276023513268551766) (lf 7315497005) (lf 7315497005))) (node (node (lf 96217938911371) (lf 86866653634590) (lf 127552744914956) (lf 96217938911371)) (node (lf 9002857884217955877012) (lf 8264898036627138740254) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7852433477) (lf 1116988373153202222) (lf 7852433477) (lf 7852433477)) (node (lf 9298276040563618513076) (lf 747682759824424974) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1302683) (lf 963864889196724268) (lf 7305793440084505690132) (lf 1302683)) (node (lf 2056347) (lf 9371864810638310735902) (lf 2056347) (lf 2056347)) (node (lf 8389402717) (lf 864791189650931766) (lf 8389402717) (lf 8389402717)) (node (lf 14020088513050675216444) (lf 1130512369127571492) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 6715398561535624495238) (lf 1008906378532118582) (lf 8560036937906308562980) (lf 6715398561535624495238)) (node (lf 125907571875973) (lf 9150485872852442087464) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852564517) (lf 918844280381472840) (lf 7852564517) (lf 7852564517)) (node (lf 3162407) (lf 13288824902) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13356032135) (lf 3277173) (lf 7674737322161552801800) (lf 13356032135)) (node (lf 8781505959233624260750) (lf 139646433083459) (lf 135253218738246) (lf 8781505959233624260750)) (node (lf 121509793800333) (lf 1116987273641623596) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735147) (lf 138001058430984) (lf 8523735147) (lf 8523735147))) (node (node (lf 3422724115) (lf 1144003926154002462) (lf 8781388847497343172622) (lf 3422724115)) (node (lf 135802102669463) (lf 7379481342685233922078) (lf 135802102669463) (lf 135802102669463)) (node (lf 122609976533143) (lf 9372062977818008420398) (lf 122609976533143) (lf 122609976533143)) (node (lf 113039213253971785714155574) (lf 1130538755930636302) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 10671546511) (lf 900815593925050414) (lf 130851816718356) (lf 10671546511)) (node (lf 12685058221) (lf 9298275992726942973982) (lf 12685058221) (lf 12685058221)) (node (lf 6510338079) (lf 1144014369366589494) (lf 6510338079) (lf 6510338079)) (node (lf 1148555360443678942) (lf 1130531060959739942) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 101716168335525) (lf 963875879145463872) (lf 108862657576996) (lf 101716168335525)) (node (lf 963880284776317062) (lf 963862685006069800) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274535) (lf 9371954905720602493000) (lf 7047274535) (lf 7047274535)) (node (lf 3359035) (lf 1130533264412213352) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335443) (lf 3293511) (lf 16846274670) (lf 1335443)) (node (lf 15772000427) (lf 109964249694280) (lf 127554489745446) (lf 15772000427)) (node (lf 57729259970569) (lf 7379508371979579588652) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121032745) (lf 9372081008709192351820) (lf 8121032745) (lf 8121032745))) (node (node (lf 3020005387) (lf 3473791) (lf 7231790286609372577804) (lf 3020005387)) (node (lf 8929043885775664726162) (lf 1135024764781297750) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1712209) (lf 7896026214343152943150) (lf 1712209) (lf 1712209)) (node (lf 893009) (lf 698139315498287116) (lf 893009) (lf 893009))) (node (node (lf 98966046916740) (lf 107213658685480) (lf 828744804740546580) (lf 98966046916740)) (node (lf 136902151184565) (lf 7084369466302363254814) (lf 136902151184565) (lf 136902151184565)) (node (lf 696393) (lf 900818886755680308) (lf 696393) (lf 696393)) (node (lf 9150697582724241866934) (lf 1098963531162615828) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 88255274378863047984037892) (lf 864790095440904244) (lf 936849887629803542) (lf 88255274378863047984037892)) (node (lf 12819292319) (lf 9150368779262130241576) (lf 12819292319) (lf 12819292319)) (node (lf 942183) (lf 9371846814931498893376) (lf 942183) (lf 942183)) (node (lf 3293449) (lf 1507483) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221568645) (lf 3424599) (lf 828744803935240200) (lf 13221568645)) (node (lf 846771849111306380) (lf 112161125466188) (lf 15973417070) (lf 846771849111306380)) (node (lf 936859236700815496) (lf 7379562415175108132908) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 109412288176133265261412394) (lf 1008923970718318676) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 43432789794823) (lf 819744752982736926) (lf 936849886958714892) (lf 43432789794823)) (node (lf 103916265447573) (lf 1144052852273938499) (lf 103916265447573) (lf 103916265447573)) (node (lf 123159329734856) (lf 9298059828740921819182) (lf 123159329734856) (lf 123159329734856)) (node (lf 66528305913909) (lf 1062934733606715404) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 118209782145159) (lf 864785697394393132) (lf 828753600833699860) (lf 118209782145159)) (node (lf 1548459) (lf 900806792530427934) (lf 1548459) (lf 1548459)) (node (lf 1827019) (lf 1135006070466052148) (lf 1827019) (lf 1827019)) (node (lf 136905708339384) (lf 1098963531296833558) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1368103) (lf 1135006070465912884) (lf 8781587010278994346006) (lf 1368103)) (node (lf 1630403) (lf 7379562412976084877352) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 1116998268757901376) (lf 1990851) (lf 1990851)) (node (lf 3522845) (lf 13154345028) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617434119) (lf 3309923) (lf 1044936277747367944) (lf 2617434119)) (node (lf 61026049777679) (lf 5637783619) (lf 129755526299716) (lf 61026049777679)) (node (lf 59928551661581) (lf 918828887621337132) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 9372063005305799114848) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1171597) (lf 107212987596830) (lf 7674512145478718750734) (lf 1171597)) (node (lf 65424633159703) (lf 6641602572536254922782) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726246480931749908) (lf 1008901980485746734) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1135043461982748852) (lf 1130511268139532302) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 6241296397) (lf 1008900880973979692) (lf 7674737328758622568468) (lf 6241296397)) (node (lf 4362575917) (lf 1144001175227056158) (lf 4362575917) (lf 4362575917)) (node (lf 761941) (lf 900819986669961270) (lf 761941) (lf 761941)) (node (lf 1139548161054703804) (lf 1098968479434702884) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 8486322024707295297670) (lf 1135007169977540662) (lf 1044936279626416164) (lf 8486322024707295297670)) (node (lf 8412634141899923931268) (lf 918826688598081576) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 1135017065582280776) (lf 15638241477) (lf 15638241477)) (node (lf 3309863) (lf 1062963871671484496) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740205152082650513412) (lf 3277175) (lf 108860778528776) (lf 9740205152082650513412)) (node (lf 4362461225) (lf 117660831105108) (lf 127557308317776) (lf 4362461225)) (node (lf 8707800064226900869260) (lf 9150548925446248644652) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826438094895) (lf 1130512367248523272) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14161191059) (lf 878296496611885096) (lf 91268994875406) (lf 14161191059)) (node (lf 105015642742935) (lf 7895990176750040891422) (lf 105015642742935) (lf 105015642742935)) (node (lf 999917328870719638) (lf 819754093462863924) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140204444672231) (lf 675621316220600340) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1581215) (lf 918841538044854318) (lf 7231862349700968775702) (lf 1581215)) (node (lf 1564735) (lf 7379472340983537303592) (lf 1564735) (lf 1564735)) (node (lf 8523604047) (lf 8265105215404137693238) (lf 8523604047) (lf 8523604047)) (node (lf 9408965512754617893054) (lf 1130534359494672422) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 128105521160359) (lf 1008913531800387648) (lf 127554355527716) (lf 128105521160359)) (node (lf 1646665) (lf 8265105207707556298792) (lf 1646665) (lf 1646665)) (node (lf 7986798631) (lf 1008918473160114252) (lf 7986798631) (lf 7986798631)) (node (lf 3350935) (lf 1130537662458789992) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p38883 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x153aa0bc685282b1be42e1430180ae4fca17dc2fb06020d62440c7ff1101216e443885b0b49504e0c981dc90f7221443d5411803202daa07c6410cd950362158630a8170bd40ee5409876a00b41e754078c821a22a02c6050d114f8e9f186688def1edc3e146f384460d622cfc6f70b3e1bcaa01c02d0a0950060c585ff05be071a9ffc18b0c02071a9acc60b26b14ff612981c4a7f7072c34553f98496036a9fbc81f27d607129fac04126f14fce1db85fd09c60fb29f8c6a50de94fbe003801302314fb64078818a7d721343ef53e98a7e11ea9f3d38b10c54f9612a81c4a7c716e436a4505876a175426b83ce8a07140c29e8504a64b01dc99253e189b20f3a95bc3bd256d4f3616f93cca7bf17f427683eca7bb21343cf430d80ce0232185c30b068a0c329edc5dd0e6a18da9e6c18b27994f66125868aa7af062c12981c527ab030c9e9c7db0f5b21f43d653d18016001c0a053cf800e050a9e6c5f700be071a9e5c6a90e621c7a1fac3bf07e90b6603883f885ab0b6419e82d4a7934aac0b8530580ee4c129aad3551a320db460e535586c60d741af8c2c829314e429983a10ef505160a4801302891b7e38193548db3064402181b48ce71b7c2d586d88cdf19cc2d4866ea78f17d431153c58bda06f29e1c6410d0d4f061ce8304a77f03ec0a153bd8bca4bba0cfc189006208cc0cf53bb81f60472390c6a90db51c7638e85b30e414ee60c981df8c2a077a9dbc39726314ed61de856707c51ff6451833910161ff29d9c2e5113a1fce44187f2a7631c6c38c830309fd4ebe17b84fe90eb20644438874a75b065410e8022a72b015c9ca53ab84961a229d4c0150b854e9e30083eb876e0faa9d2c3b700c60fb243bc86b10ed4e8e1498358a7430d041a9823ea73f064c30885c2a73b1a343cc539b83fa184403481daa73301fc3e7c7cf110e1e6a3f2c87d0fc94e5e3468862906b4e2c41a5395876e0fac40bc07f102e22143cc5393843609b2356c5c30ea21ab42a753918c0a18ca9c7c38307594e361b083ac879b0ed41e6538b910a205a9c4c53b0a9a11f29c3c189033d4e161368688a6fb1d449be5383876a172c20b83cca7031e9c3e8537f8d12086c1ac537d8d56153a9bdc5cb0836188a9bcc0fb02314dde2c783a70ef94dd63a7858b0e2a1dea9b9c38b025205c29b8c38f018205ca9b7c36d0cb21d629b6c85310aa201a9b5c74f07361df23b1c56b0ec54da633c928482431d343b087630d52178c2e1411b8236002c0904787832200f42f582c5040606ea3c2c0050f0e1e129b3c64708a50ff603a83fca6cb1d3c37c877b0a7a1ac29b1c5930ede4d86954884e8f67220c3d943fd877e13ec30983fca6bf0e943bf535d8bbe0f6a9adc5e103f618d29acc19305e607fc0ee53578b9a067a9aac3a10ef14d4e30581dca6a31774319534f85360d629a6c3bf085e18241fd534b85260c1a9a4c01902854d1e07d81468eff1d3c3bf5345877a06440258022a68710ac97f53418bca11d41f1533f843608fa99ecef11dde153a99dd33710c94ce62f6804b07bd204e4268812a66f221c3e75335885e4bfe304933281fb03f41ac47d5808e0b3408e478f8f1e1f5204dc15b01351f0697f87c087ef0efc1fb5333877e0fe2998c60f265f185c1375325877e4c92996c5770b0231aa98dd31b0f814cae33a82728933126444fc7910f8d1e5e3cb87c09063227c41853298c821a12993c74f03be184430a877ea64b185c1fc53238c2a0772990c19303bd4c7e0808140a63b03ec0a0531b9132213a98cc21b04e54c5e1df83fca62b4c042c95313877e185c1fe53118326185c0ef530f8ace12dc23e530d90221e9e43e87a6905b226441647ed8d521b523cac7950fd94c2e2b4930986f24c1e3a68762901f221c40753058c2e0772981c7b710a11e463c888308f2f1e5c4278592a603222c42852ff9132222297ec813109a1f4a97dc56b09054be61b992d6a5ef18bc22352f58fd6220c3dc47798e9e1de2979c80f110e2192978c6bd06d21d5a977c6410cd5223e3f58883111d4bb63068684a5d7086c137463b8c0e18c231cc6390b4e18ea974c5b30b721a12973c5a70b521a12972c79311254b8e04e864d25ad4b86306871a912f225c44c886c90e31e4443852c586d64b1296fd2a911114b763a3857f0cf21da2968c36725a14b6e187834d04ed4b660ca819706b14b563a3857f070e19e496a83aca5af086c12252d5a53e1dba3ebc7d7110a2032969c74d06f6199c3b252b98e8a4ae2968c7450aca1af43ab52cfa57a0eb23f1c8030f6f22343db478386ee086c0d292cd08e6090210cc7830fc60862966c1a525970ddc11f47e9911a1fa2964c3c10786153a963c2b125814b162b286550eb14b0e14992c184360ddc1ac52bf8aca059295ec88b10054aee14882e4a57315943ab52b78bd20f8295ac7cd0d1b22143eb468b8d1616c434648098f2a202242cc78310b2169244fc873113d222e446888aa55f1d1c95752b390024ac644c87c0a55f160433c83930ede4ab60b992ab91421f2642a87c8a553226444b52a7813a0912952c33d060d4a8e44b889f0f2e1e4444488310eb214ac24d52a186ee090294fc897113220025aec5730aee2d723c9c7930f79434e868869521a54a7625585730b254a6e2ac836102c94a662bb838502e14a5e25584b11c01) (ReplayFast.packedGroup 6 0x47548ee805b04a60bdc06191f50f5a17fca4540f980ce03dc44692f1007e03e20aec48b23ed03e69ab91f881ef4bc4005806723f252040a1814705b6285407b82f321de122c8ee40f782d600ec01c803f004a47e407b90f521e6425487890ed2706203434681eb27fd03de2458487091a47b47aa90af23ca44cc8ea808f076a4e0c0c5805b101a1e043d480f901ee030c0af815d04b209743fd4a15a3f251f4a44806725e2002c0a3814302d652048fc803f0072514401d8025142a28645e7912d05e6477485591db225e477c02e9490a25b523402e948f2152474c89691d72923023c9c181090f022032a47c05d28f6206c3d68253019552368f681eb23a951460339450a9171f6c0e45489810a4bc2a43d0a908b6474aa40c06707ed51461fb945123da105c8f2547f884210548f352f180ce47e41fb92f1011a0784100820923a243bc8ee860100b6094c245947ea5e3019c046806707ee47e4a4092f1290b07f435091dea5e34bc4993848b21f9520e40083aca903019c1fb92a323f151fe0e287db0f5a031c04780e921554bc60f092f128fb1a8487a53d380b6094c2fb81c4a5e34c9c35091d70c024f4c9789458a8eb108487a53d380b6094c0e293d3019551669d39453a7d64ffa952d2a507654e0e22d9382a8a3102c20091e6a83f180412993b1a7624e9a9fec5e507bd4fde106889925454f86a3d860104a64ec29efd2e90e314ca63029328a1ef122c24490f6a7af031c9e981c4a76320843f081c4a6df18440ed5357882a10248f253278d4247b2978c16b258b0b6c0a252a3884210248f648998c2e0fea446c60907f5221e3a292a2910b4b24a2c48838c2a4ec243fc05b27ad21f62fc93f690e7064c993486b877a51d2434c40f28a52186028945090bf01549fe485d80c6507a42ac3b727bd214e0c49356909b1d149b7475b8e8a1d6a0d1c189034506760c4819c834306240d043c9876a0f221e5c3b507950f461da83d08393062c0e441c38316070a1f6c3b707d907160c581c48ed71d1c3b547718e8e1dc23b6c7470ed91da63a3876890971d1496248498e8a4bc23abc7450ead0fa61db83e88eb31d143ac476f8e8e1dba405c41b27c11f2e40587ca8f7f202c3df47f990aa1fe2414c85510a51ffe42a88288f1b1ffc3c647a18ffe1e823c5c84d0f15207e426881e904f21cc41347eb91061faa31fc88d0c7d1e2644687888673223419c4825911a209241cc89910711fbe44c87ee908f21ac43f483790fa20da3d2c8870f491e0644287808c7f21a431f460390c2180a2d2c85f0b49210e42e85a48a63212c2984841908e14c241cc8410a611fe642485308f13210c29844c59072131219cc7f9067100163c480048f031e04002478b8f1600123c6c78d000951ee300806309160faaa3cc60f07e950e602e9438a7ff018c9ff430188220c0216cc3bf05b14f160c893c4833f174c0cf53a780c64e9a9b3c3c126cd1d8e3a68762a6e316049b85341877a4d029aec3bd26b94d6e305935a820b056408246b18ea21ac2113c195044d1dde3a787768ef71d3c3bd477d8e9e1df20edc19303b507660c981d888a70f0422941bd832206f20ddc191037506de0c881b6837306440dc41d78326075a1eec3bd07b90f8e1de83e28c971d4c32547618e9a1d823afc74d0ebd1d763a6875c87f70efc1fd429f832e0a7a265c3c3099506d60c881b482fb055c0be47658e9a1d9295cc36f25710f7e1de83de87b70ef41ed532380e64c8aa24c61328914d660399358a6eb0e849ba53778e9e4dda988c07726214ce61de9338a5a715ac969547780ba018c876547588e20f7aa39c34d068e0c1aa38c26b0d1551763d4880ca72f106ca2e424983fa4c120e3c5f703164e5c0e3424384860cfc124546f885a4cca3fdc53106721fec424546d80d64ccaa35c08f018d4f8601a93e0a8d3183c99954678c8219a2a0dd3ed07d54e6e2f2941aa5870e7496147bd8f7a0ce43fdc8550ff507760fe806903264e6c308826304d20772a32c2a10239518e03481fd28151f863ff87e0a8c3113c24041dd83ba517e1758358a8bb00d49bd92f327c14e5e9cb8622a647064c1819322a8b7064c17a861503b1502e0c9940a9077223441d53e1876a172c9f053e5876e4f92a2cd37d0a9e040c265545781fe153a1e7c3b5079d51560c581c6a7ef062ca1c825f27ed077e03981930606077aa29c5c90e5a4f1a982c19326094f9627283ec908b062c9f2483f8a6220fc4418844a60b0bcc98254518bee4ff2a27c071262d502e30a940aa89b01249bc479f909a1e7c03f541980ee4c4a27ac4f52831512e30483f9877e0fe2a24c3bf00ea13ec1fd43f987fe0fe29b1c57526c5511ea158634a88b080404647a9910a1ea2a21c01901b5510601d808c8fef22643fb8338a81b1824a06543f86ee0b5a9fec18b03d24ff2a1ec6a90e3150ee2ed940ea87317e424a83eaa86b0efca1a5437877e1824a1ac43307f122060c993048deb1bd444087e0a6a7064c9a954338e12140a1f0c3bd07c150c61f5942f818e50b63d6881aa85716a434454298c0e18caa13c5450a7e13f2a12c33f04d9506e1de804528350ace15f82b306b1508e163811aa84316d42db8022a83f0edc16f93df27fe4fae9f5881ea83b0efc2ed80450856506e23c83de88ef11dc235854ea81b177ca06541989e2)) (q (ReplayFast.packedGroup 6 0x612062c0f72162031421c843307fe47e48c180c9091a01a4100860b03b6092c074848b215a017424392f121423a9c75483e91032206c40787ad018e053c000909b0a0a42dc8558735058e07741d8832c890f0174245808f0066031ca438486a15b01748bf9135285a0fa2246c0c9230647e407b90b1040201a4074860b03b6092c06283ff09160174899881b0f5a031c0478699216903268c191f901ee42c4100806901d2182c0ed824b018a10e41ff93592646017424590ad22764efc0b580c9091a1eb4019881b27e642e289dd0ab00ba122c0478033018e2d043d684d910364fcc89d50ad80ba42b48f4808f285e4fca8c3c03309b22d028c1d0b1018a10cc8fb517f89ca45fa8bdc7bf02cd2d06047845b168143e61ca83b2a16343e402e91f9091603dc03480c507fe45ec04580e92162023c8c091fb0c22076ca09824b018e1eb440d83e927e613948fe83032305460602e943904ae50ba8bdc6a123f144e614982cea1f347e487c9326a26b45fc856805928d5032e11185c28193032c00180c8a2670174a1c83e909ca461a87dc5b10cd143e607b8069262502563248095044d03de07b90fca1e318349ef40f7a3b203dc02e80c507fe47e4a3d88210fc2180412981c90916206c3d680cb025203dc02e80c507fe47e4a3d88210fc21804129848b10361eb4063808f21e2507a87bc1250f0943c687880ca81ef03148fc80f723aa10cc8eb47dd8ba2023c019823101524c341e640f7a3f203148fb83ff086610b4074806b0d42094c02d80f723ce42c4047803308b6031c3d5880f0f4a0f34054859b050e1f7287ac591030943ce9739390a1e305ac96281c8a1db1814871c5db0c6542be3d480c2a15313641e550958bba181c39786329eaf0e841ac4a15a5d21c8a43fc5690eb920762f283e28c6f183c98b415d80b64f8207bc48f262e183c8fd40c5a3f203dc31b80c500d222640ae90e321e62074046803f007200ec878909510fe285487a487f80c251f427690fb281643ba40ec1fd21dd05760628069113247e40ae91f901ee18dc062806911322074100808d004a00fc01c860b03b6092c243803b142a21fa5a0c0c728ba0f2a50ac60b040228545a093db09ca053c6f184d722712d060a7912e90ff01648f290af2266477404791d327b6031c8f987ab09ba175440783d0890f46048bf90a109160174047845b090e031a40ec0c500d218dc07b91f9103a21fc046803b0d42053c89a4a15829e44c243fd1f9290a0312423c033270520760348899103a023401f8039283520760fe917c818b18dc07b91f910fe47bc06290e321da43cc50a90f70c0a47c487793db21f2180402f84e507da207442386390e4a1ccc87d82df27e12856062887f23de43cc07b90e30c6e47c45e78a1505b604b41458b4102fe365a062c87f0c6e03dc8fc8f5723da122c02e945122f62f3c07490a9011e516406294878f5a206c27283e8a8b3023c02e848b02560fa440d87ad0502031aa28d1f901ee18dc8f6848b28a2523ca3d88210fc2180402e812928b151d62ea83cea8a351ec40d87ad00ba122c12980c7011e507e07490a0a6af049406151ed90fe47bc8fb4f5783c208247ab848b23a20174a0f4f57841247bc8ee4b419eae2d040948d609eaf04b40958b2090ff43f431b80f723f24b6ca28935701d23d5c24591ed23aa42bca4685f7011e2f4c095887e9eaf4d5c5e7948d23ae01647ab947b291e208409487e128b3094c0e45451a5b618dc07b91f928a2122c9935451a6ae01640f080e928a251648ebc6a123ad5166a2c8129291d51468f691d5215e17dc9fbc08f0fb94d5e8c0848b290d4a8e5e9812b159947d612981c4a3e308248774005800a031a8e9c45508b6479486dc03f0bbe0f7a7abc5f70c0247b23eec25327ad18de8fc87dd0c6e51d48f7840921e51f769ab803f00d222640468201254518de8fc9357007e03dc86d92db25463d5c10480e923a6023c20485df291201648ea825327ee47d4a2882df03921f6c3ee87ad108e031c8f88605256e18dc8f9872527e1522630387330c6d4fde2f785ff0c6e1ccc8fa50dba3f2436c9ab803f00d622349fb808ca90f45ec02d9181230607aca0f548199a604c464d543d8c0e1cbca1e51dfa3be07ac8e8547f8b360f32002c7ad000951f601985f527064fb69f683eca83742848c1918122fe17d4245805d0066506c9c1545189ca139c8fa5357a6ae01ac446947ea5e3139485051f1891e122c8f852db80d60fda8f7c06b1119474e20490aea25b163c0be50db881247727abc40923013d56227809a8bfb3d4c7ab854e82bf0e7496d40f98f161f7a07bd1f900ce4bc40058025007e00e401d80f701f2050c0a3816b05b652240af848d212a43c486d845b1eaa51dc8768a150c0243dc302912d21de4f6c87c85d5079a203434685fca25b515408787d9101e0f2a7aad35921dd2856a3b90ed28b24e9c30088210fc217f614081c8891b122c02e948f091a4c8c30581db0496032c3d587ad101e206c1f5859b0bfa47a485c87fb88b60f32246c05d091642a48e99487011e0314243c7ab0f5a203c40d83cd0b360faa0afd48925e2002c033814302d6051c07c80f7111a00ec01c803f004a47e487990af23ca44cc047845b02be182c26c83cb10221e9c054823123de09762ed863482bf43cc857808f05b6) (q (ReplayFast.packedGroup 6 0x7dc7ca55c9877a3eb401985ad0c2208b44a5845b1fbe57147fa95c703c207bc31a843b1d11571e1de8fad0bb208b401983bf1f9623fc1008e89080e5702ae2c3bf1f960ef47d6840503e2214c4a388ff0fa6022c9ee8e8900ae01faa54c53b0a9a0ef424195bb045e252cae294a90d3a3aeaa54c53b0a9a0ef4241822f129657141a0865312d21d94a548eaeab8b0ef4ae1c45f1f79570602b94c4ab7f0ef47de55bb8b5a0ef4add82311296117c7a881b903f656f634e8faaab773a9c0dc81f71d5d56e634b8ec0ab6f05640ad89351266008aadac22f1d4d42e630b8077217156ce16281b6ab63029c0b355af89461554053816729ba567aad6c38105c20eb4402c7f3100956ae3a986470a9d56a60ca819304d9569e2ac9502ab4b04d409d8022ab4715d43a385590f11563e166958eab430ef41e0847aab3f1554232559d8d961b4c2e1559b8b66169c36d5599888e10fc3049316a9d30e34a745597a606164aacac5450a7e1402ac9c419082e4232ac8d25520ea109492e47f98e8a1fe2ac7c5eb037956361d2958b8e0209d62c5877a84e309d41a38270ab13072c18547f98ff21d62ac3c6e10ef556161ce958383965606a39826eaaff17840de557d8b0e55ee1d2877caaf315a498355778cea06fc1cb826eaaeb18540ec557389920412ab8c375260d55be29a8500aadb187c946556b8cf655a61c985830edd0abe1b2819b055d221e33c88872a45545e0839516aacf15843ac47fd8e8e1b9c14887fd0ed955961798073263905d63b892ab02e94cae05c932aaac7179c0db55618e061deaaafc3390fe20b82aaec67b0ed5556e0e5826e85570a4415554e98aea53a2aacd2a92a4521362b0884caaaf0cdc11582aaaaab1b0c447446588921192aa9c6cf0ec154862bd9520aaa30e1c3b655238afe548aaa7c89529e955361b486c30ead54a62b4837b0b0e0e84983877b0efa1974a945541815e5502aa5c21b074a09caaa4c5810726548aaa3c1a5059d55163058630aa8719ec3b755418156008aa9fc1a5041554f629f8480aa77086c06d483d8bca0f823fcc7f911251e561568795107953ae2c194eaaa731514240553786f654d62b48760aa67194c22487590fff1ffc23055318892118244bc8970d45223e1b4888f0ead54be3f987c4aa5b18440ec552b80de09caa94c60d0241549e0e9952581a609b2a91c6790edd5486372876caa3f16040608174aa3b08fc2f381baaa370dbc2b2864d0eb154660d282d0aa2f1acc169551583820b8aa89c4490935544608382d4aa1f01bc01154d18b565342a86c20323d1542e03a931caa13227c24d4a158c1a2852a83c61307e920c64188496aa0b19fc3b75503821a0592447c88f055954063b78831093553fe1a68240a9fb0d1c12054fb8aba1aec3ab54f98a5a1192a7bc57f29d553d635d92b8a9e71fe445054f1872e09caa77c6f10ed953b609682e4a9d70e34a74c6e70ed90a8e15187f6a9cf0d942ad80a7022a05a2a72c0d504e5538e97394e18c0a18d2a6fc60b03b15356a6a8154a9bb209c3dd47ff8ffe224aa6dc5eb036d5366229854ea9af22444138464a9ab1edc3d854d3847e087c33454d18b7219a2a67c0470369464609186e1061141560e5826ca08717840db503da322410c03180612079410e8c8905500be410a8c8c05300aa015c8c854cd8bb247eaa65c5e1299300f40dc51ef886647baa63c601038953169cc91faa88701bc40d414b85b6092c0bb806d2886052aa61c12d27fd53060159399292d52fe40d826b027a036aa5ec05500fd12161b28291090952ee2c3877aa97301c4a3454b78586046aa5ac10d174d52ce0bb814aa8eb1374a3a479f8f3e1f7a3d6c06f0f5952c604781c3018604bc3c254af8f321a344304487a66e121aa56c029083a44d2a45c5ed291552ae3ef83ff0f3d51660239458890f121c0d045378bb214daa54c5dd03fe1cd49c854a783f606eaa52c041023d42e62f6804b2171528e0ed92c32825528603982f32825527e02385eb059a06eaa4ec04507b9526e2f483e2a93313dc98b54978b9a47eaa4ac5ed00960f8a113c649044d524e2dc85a90db55246013948f80a201faa46c1f72609522e02583e0a90f11541e6486b885221aaa42c2c3022d51f62ef843510d551ae02492b690d701144355465879e0f342ad84c328bb11944138840a1fb07ec87e48458bf62112a2cc2050bc2514616181baa86f17ec42f542d80ea4bfaa0fc455283717641e653278c124c9a9efc5fb004e4f7a3fdc5d90ff54dbe2fc802726dd4fde226864aa7e30a4c18453e58bbe0f829f0c07125fd4f7e12f938380fe4e740e2536f89124e52993c42f05b14c3630b81daa5e31e043d180a8a3fb016c9fb51fb806208b49c351f38bd606ea8f8c5330a0147b62d39332a3d300f404651d786ee4b5a8eac0b308fd474e034808ca30717840dc517f902a1e3c0d0513b887a023289ac4d9079d44ce2ec938725fa0f3a87ec60b0bc242e6a0981db03764b0c0dc50b78bda06ea85ac5ed037142c60359436a15b00f40da50a980d64bfa29bc03728ca06820f6c5f703da0712242c21707120ce43f882e488ff11fc29b8484a1431804031825509124ec2754c0352151206e135861126411eb6135936e891b0e7c18444878542046a07bc06127c9032636385c2818b031487e40c782d6) (ReplayFast.packedGroup 6 0x940508c212b6e015cade869d1dd25704125826b1eea07a430081c527f21f6420393371f56067c0258f58ab7b015c1db8025011e1a74ade8fab009601247ac8f15031207bc0cf95c70f9956f620387dcab6f56dc34e8fc6ab6f183c99983ff085256f407395b6ab7b1f74ade55b78d3a3ba27bcc3ff084a52e47e34ebf821e3c2a610c0a10d3e1a747ed40a184623fd424d802506820d4c122854d0a760d3c75f81990312174c0f791fb0f9a3de4adb84812b8a0edc02b94c5080e10347d38fe900920b5c78782a718420284ae3c1090f01571603d80252b8a0ffc07894b91fad57160f785d323f61f4c9ee87d10f4e08c4a629491000602a422e89511dca3f0c21594b8ab6f3afc0f785d323f61f4c9ee8ff5093600940ad8157266a5714a62949100ae015477095b71ed957162088fd69ef307bc2e991fb0fa21e9c3028231004a17747bc80a90006023ca6283ff0c621cd42088f8b29723b6aae1c41108463f0a7bcc1ef0ba6009422e95c31ef20ffc21a842b298a015c7e14f7988aa4d7275fc23109360d041a982450a9a056429d815b1d7e3d8c9a28047035608142418f79184204347824f1f8d86045478f4f7988be3e2275fcf791ec608c424d834106a609142a681590a76056c9a280470bc2120c75f95b30eca57140f48f6b1e063e0422f84dd18bd57165c0865317153afe1188f671f1207a475f55bb82b6055cadbc26b01b53de6adb81fb1ef156de7fa860506820d4c122815902b61eb4a0995b7268a1784821863326b60c541ff8edb1f121f7622f87dcab6f3d349ac81511e4d56d61a78549281656d2989c501262556d6ad986b0a013038c1394ff58d2a40727efcf07029a3cbc7c48fad85e64f427cac15902ae05347a68f2705e605027bcc1ff1e993d6e0248f009dd73a7c0a68ea49d7f117c5c04e8981b64cf2458c60b03b5126e1a08353048a05640ad849b1d1206449a28935004622c475f82310d2a3b0275fc53b0a9a120c1a983491d7e4024775826f1ef20954053897e9dd707ec34b8ff491630d041a982451d12056c0ac853b0a9a4d14241849b069225244588ebf20123eb422d8fdf1dd656dc78bc0e704e53bae12b80e71dd522c61a08353048a14ec2a6815b02b23a249a284830322008c0cc849b069256ec13788b09d13126c1a08353048a05641a4815b1f2a56d44a495cb04e609bc0c98023077a3c5cada83bd1d7e3d6c7d680a508b657147ef8ff501ca571c0f78e88ab9756d40ac815b2b6e572c45890091eb609540188f790326008c2da95c503b63fd40f095c6916356dc0ad815701b605640ad95c90326008c1de88b0ab9756dc0ad81571d82095c06d8e9aab6b572cada8ebe9f2b126c1a08353048a15340ac83490a76056c24183bd0046064c13795c12b9256dcae58f951d7d572e11682311eb55726ae4825704a63df2ae4c54d0a8614ec2a48ed704aa4cf2ae0c15b02ae036aa54cf6b04a63b727caceab1d363a9c129822f2b6d24d60ac815b126919460f191f88937126c1a08353048a3e540ac815b0ca208bc1188ea70322008c2d681b903c252a434f8eb8a95308c41df8eb502b605641178ea7268a3acc29d854d09063aac1a983492b8209b474d94a904a619644bf55c180c618040728e69005a101c9fc54a99d560d4c1a083490a7609b474d8253260e26529fcc15b02ae036c1259382926b06e40c885ad004519461a08353048a3e5424d86510a761534241893512923c5e07389509ccb0e141d6494982b2056c4a4894b004525464a8845d08b23aca4a8ceb908be3e9a49ac35302b20d240ad815704da56dc4588023129a22b449a89489163055c4a8894b116224d60608edd08be3a6a328c49b06820d4c1228f950a9a056429d815b077a4d1401185b7129a24d478b84811292403447e8e6501160ffc32884a51d723a048fc8fc3014a5702806c94308723f2e7e581e303de39c27e5cf4b03d239ba78bc435086e083c47e8943928607c40f58f4a92873d640f18f74926b0d041a9824502b605641de80230b5e3e542a6853b07be12040ad8159077a008c2de85b709870d4c1a4868901ce09b224dc34106a609147ca81590a860d240ad8ebf1ef2126c01181910b5e16dc2de8f5b045a078c47e89351f5a39947e5894d1e2e250c1f384c312ae1f6499b94971fea18c434287010ef53c5e0c8834106a609142a6853b1e2e25242408435086e083a78bc1910116083c21a84a51fbd3996999842d0856083a49ac34106a609147bc81911eb6078c75f822d11fa16dc2a6853b078a533424187cd12921a3422d8fdf09863f2c99993350116083a261c15b02ae180403184c289370d041a982451f2a3de475f867502b6055c1de83bf1f5a3f2c019860100c6126c7ad822d0bb2078c9c389350f99126e7bc83bf1f96018c30083bd1f5a00cc2d6815b02ae06e40de81e109363fd41038e89080e01fc3cc89358d1a130e8fa81c527f23baa24dc1e11ef20efc7e580630c020ef47d680331cca0d4c1a484050b963c5c8068813103e0f3c1e6884707d60fb42ad8457098615e43c4882f093602e4129826d014e24d2806c7df27a61a8477580e51fbd3c5e1de8fad077e3f2c202861b03c23de403180331d12084416182c500fe3c5c806879b101e51d27cac54d02b214ec0ad819300460ef42d6848329523afcae48f5b0372)))) (q (q (ReplayFast.packedGroup 6 0x6940fd82051f72008cae4879d116e25bc4c1897b0fca12e425e8367051a25fc4c683850ac60eb4ae0d36d25394f7e0c8815902b60efc21793dea92f056c0ac834106a62e4411f9345032202842ed83ff28460efc30493df8046069c31a503d84de570280cc027005a3aca5c8c4c306a60d2478b90192b82130c81e95c9172140f61a083490c16076c0ff83b297230284a4b8e97172212e425d9335284632f665e8cbb8a3a32ea80ccb9102ae12ec0c24b9181420d0429d866f17221d827dcc07f00ae3e2a5c8c0e717213be60f78f4c972302842ed866d0b623a5c2618353069209cc5c881e103d2076c31987351ecd2e461a984c3069209cc05085db0cda16c41a08ef903b618ccae4873516fa0ecc1448b909df33be421784c30692150c050877d02b605642ed866d0b7616f401185b10b7215243178fb90e3650f444184ff05ee082c0d586da9f73130c1a48ef9085e0ffc050815b02b2176c33685bb0b7a008ca4b8e970682055c25e8fb9076606127dcc5490a8613f4012815902ae07fc10295c9030a050c1d5903d00fe1e6c3ce93370fca0a347dc9019102e3ad280cc22d1eba3b549ef8f4a9f733b247dc8f1f1ec13be6050866f02b605642ed866d0b7616f401180250b62525c31a863103c21cbc3678ef91d9a046c0264ef98142525c74b84c301ce3be480c8f7d1dde17fcae74ef99f0a17ec77c95cf80a2217c3ef93dd266a508c03f54978bb611bc21a83daa7034e040544ecd86820d3c30581fb0c66410c49a94130d9e011c18a82d28987028432084c3292e3b32adac02b004e3a9aab2d5610d09525e2ed940f0cd618141a08543069214ec34284b90c621d84397877a9e3f07bca664ecd8142130c76680031d763a147d580271e3e525c7ac94cd0bb21f4c9ee9565298a524402a8ee92b763dd2ab2c3ff080e51a47e354979d0a525c2f3940f1e3e5594ada80512b763ba2adac5e7281e115478f8ecd1f5601fc3cd880f079a17547fe958f1d523c52ac7c0472b1d55967ba84b900aa51a403f8fc70f32039c30094bf8d1a217c77454bdab3a1d8278fc64103c207a40f78f751eb23e4c0c986110bce24d4ada800f0b85130e00184c32009205e02b88170601254630286848987028426185430c0a19041a48e9489871814050834106a608fc2f389510c6607ec32086050985254630280a10c820d041a9823f0bce525c0ad8159032214ec39787610cd252f40118f1f259a254278fc1590376047c3178a1f14623c7c4d154bd8c0a06440079416a92f056c0ac934507fe51a474b94239f7a101c7eb40038006109c74b533b9f464cbe2f295cea03b0d4c1a4815b02ae036c99782d89d9b17947664f9d849657027c1d4b901e13e060738e809ebf023c24a91809deb0174a184e958ef61a12748c1f1292d17c61ea8022800717c474b8e911f7a07d4050835302b20d040ad9345047e000c75385cd00563a54432933703420a840a881531d4a3a7c779c04927753a560ad8159268a3a9c2e68697278e1a847608eb51d7210a4a3440038bca07d47798e9500053bce0ad8159268a179434b86a11eba47e4766c46f281d3a562e6949726765742001c02703ea08b4a4b94c10d2e1f443e9800300ae01543d393dd015211543368e950c823f3a748c1f5014205640ad872d0e563ef49a28ecd1d223b147ce8f5f29821a5c02a8051202a3e0477982f510353b360fa8ec91ec2530434b805500a240647c195bb1de93a460ad8159268a0ef40fa8ecd1ec6530434b8055203917c674b81f5014217c4395802d297e3a44406938b0d2e508ca5e8e951fae145c7364e959d2a183c3099018a84702842f894bf0d2e1cac2f785f5284552fe016872b0b961e6c40783cf0d2e142ca5f85f50bee3f5c1df95dca97f1e649c58e6d1fae0efc34b87990d1a1e6c40795dd10c201540e2824b2b823be2736c05707d917c673681f5297e1e6c9ee880f10ce17c49bd54bf9cda07d42e58e91101e219434b937b2ba24f1c2f794238bee3e7c74a8eb51f9e3f547b6949105ea510c7704e958a8615240ad93171d2a3e0c28090191d9252fca488ef49d2b0ff40a88f449d2307d401683c5101614147488eaf2922211c76d80e71f1d3a4603f8e9100aa3e04a118f029d2301fc02b815102b2056c0c98e9103ee3a54785804d2bb13a560ab8e949d23055c03f815100ae3a4474ad56502360b1c79f4e919e164c1477e4e7d82b239be02381189cdb39a473a80332bbe07840f881eb1cde39c4736880b0a0a39aca4f8e909cdb502c74a85f30a861524406938b0d2e3a3430894a11cda140407b93171cf9577eaef85f30bee3a54738940b03ee39bca4b87d3102617c2aefc0330b960564311939710ca39ac40793370a0a53347488e6f058e011c08f55d9877e008a2f8c5f70bea17cc2f895d91d2e5776a019021204a40762f186a9203a3e14aedc641273d57661df8fd6abaf03bc21e55d5877a0efc22155d38bca571aae8c5f30e56188aae7c46f07b557360d7823eab97056408c55c788de0f7aae2c43907c150860ac815b2841254625c8634893713645ef40a1a022126c1a08353048a0284043853b007e15342418ecd007e08c4077895118a2147c62f55bd811e02a2050c0a11d2d56de0878c5e814302847664ff580ae056c0ab80db04d63aac610c1e90c024fe2050cff50936) (q (ReplayFast.packedGroup 6 0x16723d2c09f051a000c1fc87e50a9a056429d815b268a11f43d2881110ab08147c5481182b605640c888111702245c0118047035e52d4785481183d239c47b647a58a9a0a3429d815b02b24d1423e809f004e000c1fc87e500ae204440c8821101e1e943d095bd00fe07840f48e79091221541e5810f1cfa3a2242acfb110aa3b72744ca0f1e061eb47684e7982b605649a2843f1bad20462a6828d0a76056c0ac934508fa027c00183f90fca204405048558f5a3daa408c05702b605649a2802710aa20447628e791d124e9c1f5947f1ed53a262a183490912122c74486410c0a43b43998e949d1315341a98543069214ec2a4815b02ae09bc7444ec5a8b2015c40a87a100fe07a480e8e7982b6056473ad345087e4d6a408c057004e39d40f48f671cf220443d395bd1db61eb434c8f989cf3056c0ac93451f12055c1e6859b1cda39f42708f05028605347954e7582b605649a28f89032201fc5c089170f36008c4078047035e0f2c7828115174d215602b81e103f608147b3947b0c024fe476d409f804e0a34050800307f21f942ed854d02b214ec0ad8229045a39d43cd8799101e4e2c42a934508fa50ec73c81e1040a3e2c02b809e9cf3056c0ac93450d323ec45078f9928ea56cc80a48558a9a150c29d85490bfa3d3402b859d03fe4d64a058f2710aa3d822cec0571f963d2ca3d860127f23b52085c3bd0c0a05641a0853b02b6064c9cf802307aa3e74318409fa6de0edc4078229004e15340ac853b02b64d1423e943b1f620f342ce85d5202a563c78d809f021539d6146800307f21f9473a805700aa014c7b68f3326b23e2a73ac027050e01fa738cf8b26b25164799814d1e15283e7ae8f9928b23c6a3f2c54d02b214ec0ad81571d763a147ed8fc7004e10341db80570fca39c41168f5903224d1423e84411f56283c509809f0046011c78a810b0f3601fc0f4814d1eea2e447c9410b901e1e1408583ca9ce33aec7428fdb1f8e1f94206854d02b214ec0ad8e711eb206449a2847d088231445098023008e06bc78a810d1a3939c63f28057081a009c0ad815703de4dbc03f94c51ff21e6c2cd87a52b7a3ba49fc80db04d63dd23f2c057081a009c0ac815b08b63eac9a28f5903de53142cd84a527290fe600183f90fca3a14738815b02b20efc0c9802300923c5a738c003051a1f947ed8e851d76056c0ac83bf07f2064c01180251f561fec7ac80471e2a39ac0ad8159077e064c01180251d763f6c3fd8f59291a3e4a735c14d1e711fee20c87fb1e3d22360c981ff1d511f961fc828d0a8615249a187e503fe4c14a0585012b322232734c41d08463e9a3f2c28d06820d241d9853b0a86130e2cc81570309126e0fd863287f339c414687e51d0239a41fc80a10bb60efc2a681590a76056c73a8641098606449a2802308fa39e4023866d08b639ac0d3849a898702841fc8e750c820a342ed854d06a60d0429d823f09863a3623e866c9ceb1f941468e810d323a32738c7e51ce20a347408e6907f2182405083bf0a9a0d4c0ac83490a76056c0f08fcb1cea06449a2945908fa39e4735845b09b23aa41378e8d04aa3312754c5db069e152432090ed0b861cd439986b08fcb0fe43f281e91f963d9ca2c901c8fcb0a341fc86090142176c1df854d06a605641a0853b02b61f9475580551f063aa423e90191d6601fc3cd8799101e1a344228ec10c8219b4334823f0322141401185c31d8a069c36390ec9d533e0c3f28eab00aa0fe40ac815b268a10ac75495b51d824e7603f939d10893e0e3f2828d08463ae23f2c3f928961f92754c28d1f051f9614683f90c1202842ed83bf0a9a0d4c0ac83410a76056c3f2847d1d5219043368669047e064401185c3034e43b47cec6c70ec13aa601383bf02b2056c7ce81910046011c9ef805500fe1e6c3cc880f0d1a21147f28fb11e36116c75453df9f3a056c0ac83bf0322008c023901d82a63c0a7cec0271f3a3dc47b58f4b299a1fee97e87fa9f3b009c02a807f0f361e6499b868d108a3d74a668fb0971b3dc47b58f4b08b608b462847e5a6860fe2261c42b1f050fe61f2828d000605640ad8ebb1d0a3f6c7ba802703d2015434c8ff907f23eac9a28f5901e23de4a62859b27f10fe602a81e9004e116c20c807f0f361e64407868d079a166c42f81c51f3a3ba2146c00309860a3475d8ff91d0a009c3f293df171a3dd40f48055108a1f643ef933727ba01fc1ff901d1dd20fe4a108049008e3eac78f8f58971b0efc0ac815b0326185c0118049008e3eac7ac81ef299a1f4c9ee8b8d07f30fe4a4853df80060a347428f1782a63c523f2c003051a130c1a983491f8e3c5c3f24fb982b2011ca424b919f5a3ce23f2c003051a3a1426187e51ff12e360738ee88fcb3aec0ad815708223d7c06d8ee8851b3a5ca4b80e706a6130c1a4827302b605641a08b91047e4d1480c854d0a8614ec2a487e50bde182c30486072b9225ec146877f03d2573c5d18b970cf24cf23f2d49701ce0d4c261834904e6056c0ac8341172208fc9a29019032202842ed93df051a076cae487e5004606bc023897b03d201545c6807f17321e6408a868d1e3650dc768497b9d563df47b68f5f1dad1f96ae48905130607a47be8f6d092a3b5a146c4c301ce525c1a9834904e6056c0ac8341172208fc9a29019032208a40ab81e1034e) (ReplayFast.packedGroup 6 0xfe430885f102163f6c10087e52825042e001828d032626042f88fa707f2184405081590a8615240ad88472826042c2f3803d0376008c1df8fc31f1e502ca50878705860c547f68f350a0e3fa478784ed0e4e1374720410b8be20a344238003032626047d3854d0a7611f41a98341047e1f448fc81f102162e0404388ff96fe0f1c5c2484780060a342f881fd1f1d17c6001828d032626040ac815b0be2211c0f0820103f224d41df88fe926b1a847d58f591f8e116c019822d0bb24e1c20092fd0799211e35080a1051a153429d80030326260423e83f90c22504c3f287ad0be20d4c0ac834102b63eac22d8847077e008c01e803b047e3d6478a822d2b6d211e77489811f5605640ad8fc70802122c51e89491bad1f9630886410a860d243f245f1851a0fe430880a10c82150c1a485f128261a8475d87e5aaca43b22f8c003051a07f475743f98a9a000c146853b0326260423e83f906820d4c0fc823f0142021449a43f9908e0fe47f286971fb50fe6001828d06a60d241fc803d28421f921fcc003051a211c2f8854d0a76064c4c0847d01420d4c1a0823f126a0fe430b808726650fe62a6853b08fa0fe462e8b831472116c75381f11d7528e67d581f11ea10fe61fc8a3908b6021c6288401082e3f1a51ccfa309123ec249ac15902b6008c2d685bb0cd917c611489350be21f4249ac03d126917c60c989810f4a17c420b891b9d7608b47ac45f18326150c2a4891b0be2185c51c822d1e9a4c14a058501262d28e63508eba928704540d0491b82b2056c1f289431d4e3aec1fc81f112362f3c4a4c0870045250e11686991eb9211e001828d06a60d24100860b0fcb40240ed47d19d7208b48fc47a58fca3aca2cec70906110a362ce828c8be315342a1853b0a923ad411685fc851b1e941a083530be208fc7f8800301420d241368949051a572440d894312b200c4116897f1d221f443e987a7102628e442394a89473179401f810b01160f7c22a95bd1dc200fca10946e92ff3ba41298f7492b33d2c1298ed490371904a02428d92920d241a9826d0f4a0d042f8823f00060a342db8933045a029c7a9897d28de4e22146cff112920d241a9826d0f4a0d042f8823f000615340ac853b02b6260423e8959051a0ffc011881b128625fc1168f51082e3d624bfc08516f9206e2a685430a76152440d92ff12fd26060ac815b077a00fc01149599fe225241a4835304da1e941a085f1047e000c2a681590a8614ec2a4815b08fa0a34011895912862604219897f92fe3db24c0c9430a9a150c29d854925fe2e344bfc1e30bf925660438085172525261a4835304da1e942f88ff100063ad47558e9b1d4e078c12983bf02b2056c40d942100464ccc04589029037153429d803f08fa021c0428b97172612845ca47a58be23fc4001835302b20d240ad87a50b3a09b440d8eab1d363a9c0f1848b04a62e5c4c088ff810a008a40dc34906a61674136854d0f4a0d042f8823f1fe2000c050853b1036256423e88ff08b625244bf822d010e31424bfcf4b28ee3b54300848b011e094ca18494982b2056c011894912fe28e24acc34906a609b440d815902b600fca1080230b7a256434495c892ff08b42458ed492b325dc045900d1205206e20088ff007e206a47fcf511dba3dac116848b04a6304240dc3ff107920461a9834920791f961168f508f4b16ec1a083530be208fc05085ad0a9a14ec1de8e8c8be33fc400180a10a9a0d4c0ac83490a76056c0c89345007a11f4a108023051a167413685f10f4a501cae447a592fe260c22d848b1db917c67558e9b0916094c4c1459d81c6000a146c3bf00063ad47d1845b01c60efc7b68353069209b4770825312fd042e0ac815b11fa23fc0114003851a000c7f8409f9f46015c244848b1f623b7432086050d1209ac6108f6a8007027c74b810b094a000a1fcc59d1d69042e0ac815b2b6a4d1480c40039d2e0fe40858eb5081a0a3400187e50be217e47608ff501e117c69ca81e903de3aac7538eaf28b24d64775410b813e116c7de8e97004e0a3404f845500060fe43f280a106a605641a0815b268a08fca1d8699095e3d747e781ef00ae4e542cd94c4813f3a5c14683f92b860a3400183f90fca05640ad809f1d6a042c0f481ef1d5639d4753459d89123b02085c05702b2056c0858ea7268a4064759807f0f36203c1e686990b363b049ca848b1fea3a6a085c0570142176c1a98341033200ac11f807f0f361e64407938b28363acc34c8ec10c8250ec335810b1d5651ec30093f91d35027e001828d07f21f94050854d06a60d0429d80270b3a06640f787fb047e027c23e8fa328764dbc7d8409f851a027c2ce81ef06820d4c0cc823f0be20fe4408894901e2012462f95b70f4a3c2a408c3bd06820d4c0cc823f051a0fe40ac815b1022008c07889531fae04643d2481186820d4c0cc823f051a0fe402483d518aa03c43d28ebe833b1f3c0ce47a583de009c0ad815700ae4dbca62807f0b361e6c99b819d01b64fe408a8f031e36072c40d45f182b2056c47e8b8111fe2dfc2f893888b3b027c146800307f21f94050854d06a605641a085430a7615240ad87a5047e17f42ce81e11f963be40c9935928163c9c2838f6109da25646308f9500463d6c9c4459d80ae009c2ed936f00fe3d743cc864128764e2c33593890216))) (q (ReplayFast.packedGroup 6 0x4cdc9c583ed0d2e399c7548ea51f62217423c88531d5708a405b4ea58af2172c3508ea507993aa67338579013a01140218fb11eba172ca0d86a11d4b1124a324e9b847647e274ac47308f23e9a73cd011004a00b4015869710bb056c7d8885d1eb921f60ad8edd1daa217623c8437847602da12fc055000e00949fc407983b24044001804f04be01e4037806d086e39e442e8e951d563db479480270bea21f403f4e9583b2000c03c806f086e404412f8e7910ba3a5401395b89d2b000c02781d900fe1e6434681ed04aa000c0368e9490bb000c0278ebb1eea3fe4013939c886f01e407390110c82000c03c806d00de097c0ec8e9b1d7e10dc7e38f751e7221745c19000886f097c03c8e9b0006013c00381d91d4a1f7c9ee843700fd3a960ec825f00f23a6c75f90110c82000c036806f17063a947b68f33279a3f52752c00300f201b403781d90d423dc479a885d1fd93a6e7548fdb08263f0a21bc027086e3aba03cc25f00f23f5a3e8c1210a860d243bd407984be000c027800703b24014209807900e61f44013807f0f324e2c00180731e8a17d407b47d18bea104c0ec8e9b1d4a1f4443ec799271603da3e8c7d11d5d01e62fa84130006013c0ec901106a60d241368079004e3a6c755886110fa1f7c760881f0c820fb45c184e31d9101e603d800300f217d4209804f03b2055c03f87990d1a4e2c1f684e11f72403476b4fb98826000c02781d900fe1e64346834906a609b47dc500da58a4ffa7dcc1d9082640442a1834927a625ec320868b17061dea7a0c5cb07993bbe300885e9d7307343444e7988220ffc7e38425083e4cec7e147a59daa50e47ae43f9892a4e5212fc00300f601c4078807b000601dc1fc820f069201c41a9826d009e001c0ec90111cd6246c12f8f751e963aac3d28f6a923710a4ae9425f8006013c12f8ff91eba3b047d887a5883e530212fd5b52742000c02788450fbe4f7403f8f4104be2df43d2841f12350fe61a4800300e20d4c03b826d00ea013c003807b20220fe41088eb91cd6076473c8fb91dde1a5c7744fb98fa21e643468f6710c250dc7fc4f679eea1a5c7be4f2f88523caa73cd01107fe3cac73c841f1e5e3ee40a68f069e833ba420f8edc9d7301ec0018e7d80e203c273ccf391f72053478a4b959dca3cd475c8f710fa2009c04782531e811f4603f9491086d0fe600180072022179c0dc81bb069201c41a9807704da01d403d81d90a860d3c0ab83f91cfa572456280f10b023d9c5ca8563201a2e8432e87d107e6184c5cd830f0efe2e3c73c8ba2a01b127c0ec836f20122e7425e8b93084e4012804d3150eb11f4600a801720220d0429d87d09ecf199c25d8ba1173a15941b7929d26021d62795c46f267139f61a4800300e20d4c03b826d1cd640421fcd01100060d24038835300ee09b40ec83f92b9239ae3208a398c1e1a2249acf7104a63b921fcc349000601c41a9807704da2e5a0ecd01100fb078403e83f9126a179c79f8003000e07640dd82c3147201cc0fa8e6b1e2924d60fa81ef1eb10fe61fc8e9683b307d47c9407d87f23a5c0ec807d1e5507660ec81e10bb63de20ecc1d900fb0fe40f090091e7e3a5c001807300ea01b47b3893500fa07a44bd41d987f23a5c0ec860b1cf9076680481e11e7e000c00385db03760fe474b900d126a18cc18a8e7d06a60d24037827303b140360f085db20123cfc00180070376005c1fc8e9703220d4c1a4834f0a920c248068f6700de076413986410b861b243584f6783d23d9a806c1e121c53cfe0218f3ea0130fe474b81ef1ec53fd61a9834928b654aca054f2b82a23caa7f4ce4d0cf238927c1c715061d3cfe2f3823b03710fe61fc806701410fe61fc803b2b950fe61fc8f2b029e3c12793c0dd000525fea408afa87f307841a9834907f20284003806500d201ac033826d1e523b4c79981eb03c6094c79c8f27126a51643c38f3b12fe3bf479f84951e5e13746684f798e6650a21fcc3f9000e00e4001428d82b2056c1464f61868214ec337866d0bc61d82261c15902b616ec2de802287f3130c07780a100ca01a403581230a86152427f95cb07f2078c06240a181de03a405044c381de07842f381bb098606e25c1c60d0d1125fe21c883c898708ec00182c303c225fc04184c292ff000c035806900ca0d241a9826d12fe2e0a261c5430a7618e418f84c29eb700ec08c4487890e1e6a7a6c31502813d0609787989e2f4ad49c34f0381da000a77cc15902b6064c03b80229dd7176401b8ec5a7324e1a2fdc1e500fd168612f85fb091e4f5a097c18b0f521a340e281c30186168409787809d7f034c0014eb38b0605ca754c40d1ef13a9e7f288451ee13a560a88f3a9d1b150c1a4877c9d1315941b787589cfb07a47c24e7982621bc47a04e7586c239c69b88dd7a5660eb2610cb8d091e122c7e74c1180ee4c325e7c5650eb12e362a685430a761524772933d09123b824bfc97f1eda07ac7e34b839dd207ac76b497f97063f6c245897e970707ac3508f7092ff25fc78a810f19a128e60f481f51ee926063df88950eb125262c194eb25564dca49ac015002e1814754484788de09123f2c0b901e11f46a5e86688be31c0427e443782b200a4ada94851d3d0fe60a78f02851b16b42d780228217179401f84372b8d000e05080ef0005028600180a1051a) (q (ReplayFast.packedGroup 6 0x176c320809f0cd202cc335409f80f2181480886410b46015c01285db03b20d4c1a4815b1022217403f879b101e1a2406f826d273e027c05b8ecd08aa11ccadf941b079a3b548fc859b1235027e80885a3045208ec07683bd00f23d8c02b81d900fe1e6c99b83e520224e1c775859b1f4e027c9ca485d802e4ea2408c6050c8216fc2e0885c8fa319041a0853b0fa1168e001901100f200942d1834f00de1814320805703b201fc3cc868d0d12092ca638f84869f1814320835306924e1400180150bb6181400b86410b860d3c2a4881121da25ec35886c90d8e529c9d0866a92f700542ed8605002e1904a0b48118c0a190475c80028b47015c0ec807f0f321a343cd8003076e01e42a685430a7615244bd881100e62e442cd85a30bf23b0499e8f3b298a023c3c280f5141d2e4602b807f0f324e2c9ca83ed1722139479d4b91892a1394769497b80ae01fc3cc938b0d1a000c037806d10c20fb44bd884509ca3ca24bdc05700fe1e649c5800300de21841f6806d0d1a3df4a618f3a90c317e43008f7c90230f944bd95c9298d1d2600a80170bb6190430285c30c621a142a183490df21dea21ac3cd25fa4e1a1fcc4352ba5044622a8eaa804b001c012807903b20d4c1a481111022182c3a48861172209cc0ed81ff1f163e6476d85f907f1398e3cd8799266e4e2c1f5859b0bf24e1c7ae4b91800e223606f800290c3001c001804528451d2603c88110c16001c00190110bb619043a44811911a04440038003202201e42ed81d910c2001c00180451ed63db420380251efa20442fc83f91dad223608880070006011403c81d9202206fc02a9423111a2044ae48b910f321a3442281c50c023f3a5c8c02500fd223600380030bb6218632086050e9321843a4486b8c024ec2430c641001a003c42ec3410a761f44342425f80aa06fc03f87990d1a4e2c4228ea728f63f3a088c007000601e403d901104be06fc08880550c12010c0208045004a40440ec8e691cc62174780807f1dd61e6c3cc8229101e1a34a0d884508aa50ec78d485d808a39a402a802503b201fc3cd8799101e1a3442294ad00860764808859b0bb207147ae824b001a003c2ed83410a76190434387d10e9319a405a866a84bf054c03c80070006097c80880410c12003c2a185491e0a07fc9ac888d1fea4c4a12fc0070006010480e41118c12001c00180430bb605642a1854902ae10bc9a6825d0c62082c399831b0282140203cc111084e044403c901107fe4e6c7d5841901da3f6a088c07903b21d2442e8fab005a21ac7ba81111f8e2184300805500fe097ca5f879890c31d244358f7500aa01e442e8fab005a01ec0ec901110c201fc7ac879b0bce3cfc11d81bd101e084416182c51e2a51d47fe41118e9221ac7ba805500f221747d5802d03b240440ad8111000e01c44308ee900fe3d643cd87990476203c34680b723ea256622a947e82230efc3a4807902b2056c0888f59128706440218022822301e443587491eea076402a885d1f5600b403f879b266e203c2ec8861079e068402081111e2921ae3a4807902ae21ac1df8ef912863e4c0298b9092871d2403c885d1f5621ac1df8ef900863d642ec80411e2a01dc01681d900fe1e6c407933712860f3a435c85d1f5600b40ec901102b63f1c02b886b1eb208ec02180b708aa11cc03f8fdb0f36203c1e680df0b363ba448dc48b272921ae02b885d1f5621840208f150bb2015c01681d900fe1e6c407913490c321747d585d9005a07640ad807f1dd61e6c114880f290e02da42ed01110a717940228e668e9301e403d901102b61d241df86a110ba0094016802b00523be474a8853016e21ac74d485d8d421d2403c901112b2218448d8ebf077e2172731c1531e0d246e03c874912b20efc731885d9df20114020885c90d717944354861a0220764003804f00ee01c4430891b00fe3daca578edc92b31a843a4807903b240441a9834902b63a947548007009e01c4136886108e639ac05b8229047601fc77589591d7521864308f709d533a94350874900f240447548ebf9d923dc402a8ebe9d930d4c1a48e6b01c209b275fc5f71d7d2186772879f10c13afe0ec901106a60d2473593f904d93aa67528e638d4201e40ec8ea92b92398c028807f1d771e6434681ed1ecd3aa605c8e638d2e398a752c0790e920efc77c8043008201dc35081d92022054c7808f0f0d2e11cc78d86412b763b440288eeb04523d82731c54d0a8614ec2a4933d01c23f924a1c9431f2921760ab8fde90a73d4478385e71e7e08ec0de82c304211d2603c885d0e920094016802b0d4240440ad8e95016e08ec75447498d42398c0ec90111d4a015c03f879b101e1d2422a8f411d291d260ec805700fe1e6c99b880f202202740ad80b7045208ec42987491d5320747a84ea583b240440ad8fc308e6038405b8ee1045208ec0288f5300fe1f3c4294e7980a2037c7704e6788f20f8a731d0110c8202bc05880430082011404e81d902ae398c3cd807f00ae01540298f6d1e663eb47c54e6383b2404499b8e631e0e3d442e681a10cda0a9c2f18fb49cc74cdc40781d90b960f3c3a48f0b12863d4a3a4c5cb076a076402b85f500fe4e543cc938b07da3a943a4874b1cc6062442c485d80f239e442e86971f9d217604e81d92022056c02b85f5272a01fc3cd8799101e) (ReplayFast.packedGroup 6 0x2e0c9bb4f3b84823ce6158835890ef163c1d3877e90871b1443b88429e6b1a0c2e14f338e1a170a794c381259d3c9e40483ac9e3f0e140b94f1b8d024fda78ac39f06b13c2e098857d02e13c1e32995669e0b086c950485b8b861bf40ea83068d6f1adc42d46fd8dfa1c1c2e1448d85261232780c1a504253be610d82409dd707bca624ee98e8e4d8a3e8c4050fa1168602d85a09dcb0dacad748178822205a770c3652aad3b761c89542886f172421b47fb80561fea76dc4a32b3d3b5e1b395029dab0ddca8c4ed3806e44ca768c03522691d2e02d91f4898b0eec262463f8e9618fa10cc18d04313b361b58e968edb160c3b64e69871a39a24bcc37912f124161b789049d93018ca634ec18aba553275fc41d28053aee30794989d7307ac9e948618bce21823cfc5e90f3d3ad61df8ef89d5f012c85a4eab86ea55e2754c20729953a9e21c90da913301dc44c4ea580964f1274fd54926c24a7274dc5550962164a74bc5632b613a562b183ad0fc656c23b6c3930ed939f61b785650f6e222c0b29517257139e62ae810f06de0592735c1cb278139a62bd94ee9ccf161c1d0877a9cc70d1c19d8240984315f40958170972b15dc3a3859326c6213c33a92b1276e02e40b94b91a6c21db25c6c39d20a9283e2c783a70ef525ee224855b0a6125e6367875e92b30d3419e81a50481250e13782730126543a49ac37729fe0b4248dc36329f524162b281669203199c3b1487d8dfe5052435c3a722592186021823b0379215623484750a9d20462f195da8fa317d401685cb0fa24f1c290851727da0f3a3e8c02d10ca218c407938b079e0ba62868e6c85cf0ba419982e68933160424c816e8f4b0104a0894a483db01540f64537a66e14da3cfc04907c51d2621c90a88bfb149c29285171bd9168e0ac815b1285153632084c38c1e1a12239c5e327c510de2f987270c4510d60039332885f1cb431143f988de19a2000c0011d2e0fe40328f2687f30fe405080690102019c03580ef0a86152427f834906a609b41ff81d9202210bc9cd84351f8624d479a84e5173510d602783ff03b2404420484211dc23ad47b68fc7011e1d242d08fce885f10bc7e184151f4510be20184091f4d0fe60ec80a106a6150c1a4854902ae01ac041806900ce020413684ff17264a8c79482531da505762ec815c8223176401b8110869f02cc334425f80c621aa0aec03708690446a3a82a722fd027e30080630d1a4eac0e24079806e17649c3402582b2056c4818905004500068088079004a000404f942307f2570a04fc07b013e000c03880f100f20004012809f000601d480883f90bb618241ff86310a86152408887330a020fd2088c41d1f11027e00083ff20224e6c0768e6880030094808807903b20d4c0ac834902b6027c12f8001077e3be4217932704da39acae489770046013c03a80ed06920d4c13695c912ea25e403f879b0f321a343d48111108a3e12088c54d0a8614ec2a48ec11efa4cf4a588f3a8003404403c8025013e097c1fc80010bb607647d181110006005c00a804f00fe1e6c3cc880f0d1a05740378f6d108a3f3c32086050d0a1a243e8824b0cd225640e2415d8a86000429d854d0a92404403c8025013e0fe47d181111d6a097c0ec8003009e01fc3cd93371e3e17f43cc87a90d1a0ed41a983491dc20d3c0478fcf04e6211412b8f6d018607ec039890121ee3cca088c1d92022056c23980e1016e3b8411d805102223d4a04fc001086e3f0c04f84370002404403c815d098621847a9860b032600942ed81d90c82168c7d183bd08f2170c40886688b4739e408844c3800210dc0ae901100f2130c42a8f3e898710dc0008f6d00aa0574808807903b23d4c015807f0f321a344228fcf0c82181406f835306924e12088c02b00fe1e6c407815b1dd60444a0d443782ba037c1df80251df210dc02a80511dad10de1a483bf004a3be41a9826d02b605642d180230322130c0ae80792022507430481d90d1210da2d1c15d00f24044a0e83bf004a3be40ec83530692056c027807104da168cae484371e7e08ec10280b708aa3e24016807f0f361e64407868d079a166c0e28f848b471824a034437886e1a647d38ea7005a1e7a21bc15b1eba3ec40158eeb00fe08a43cd80b7101e507a0aec07b000639f40ec80250002000c21b815d009e005400b901100f2176c03d8eb5004e01fc3cc868d01e201bc7b688451f9e190430285a2886f013c00b8fc31df201d40388b951f1d0576001807b02ba39f4001800100f240443a4809e82bb4e24000807908563f5a04fc6991f9d000603c809f004e00a400095b51d3e51647574001a02201e4012809f04be00ac01680010bb6076421b91f91ea20ef423c80df10fa057424591811e963d740c9860b0c82168e34287d10cd110de8088079004a027c01681d902b608ec43080b708f23a547b5815d01be3b7212fc02b005a056c1fc90191ea211cc21b409f80ae009403c81d92022056c2d1809f04be0fe423980e1016e08a411d807f0f324e2c3d28eeb1dba50e47d8425f813e168c02b83e5004a01e40ec901104be218406f807f0f324e2c3d2891b171a3084a1c8fe49237015c0ec807f0f36203c808815b272a398c2fc8229016e115423c941b1f6121860fd8f3e84bf037c43083e5272a2e34610825f1ee1027e2d1901100f2))))) (q (q (q (ReplayFast.packedGroup 6 0x15ac3b187610cb61984064560f872a0c5c1d9560d8c12170ab05c33d061152a61cf94a89d2f0a443de8e9681f3018c07c8ec8ac1318bc1085607873a072c18b96070f9222843b695690dc219d4ac05607862e0e4c2c18eb302e202e4091826584ca2e32952c3950e064a92b02c38b0fde4ac4170816d037e02e41364265869a39aa113c265044d580e11587f6abdb57b4af45601871a1bc49d98e68abf3179cafc55ff83a609b2afec29906b1010e10d92d70482010cafdc5e1037557e601e81baabef4ac495490f7069a436aafac10d276157ce345923eabe3178412155ef8d261d62af6c7bf112a4b42af5c6b30e7557a62b28ed6abcf182c7be52bfa57e478c15392b8abcb0d9c2af811502c955562b281152aa9578e4019312a5c70dbc2b287b711164b8a86dc39321b557863da8ed69e170e2c78552e3920a4b8c3ac55df875a1acca58552f871a548a85bc04b216d0b963dc87eb055104c6098857d05ca54bc0b855dd8fd61f12aecc19b23c5574e10a87f6ab9f0e5c1d955cba5ea0ab2ae4c8930f263b5aae3c2450482010c8f955c38086010416755bfab7e397c3748e54ab7f1b9c3788e50ab770e1ca914f358d023cd2adcc37929961d92aa6d3792a9956de169804705a156d601d820aab67160c1c981709d670e4c75955b1956e19e453555af807e11faacfd0f710014cee99d8de50a4237ca959c3ad25664c52ac7c3ef088954463599510aaf317842ee82d4aaeb04b40948b68aacf19d405c8270aacb16e42d8871eaac3178c335555daaf61de42c586150e3d44d689a876eaab306540c9826eaaaf54bc170554faad20e4c2c192acaa9b0b3ca7781b8aa874b9c0dc553d8bce19aaa96c6f10ee1216e14986d10d92216a379c7530de554ae2ed86330b6219aaa8cc1390266008aa8bd5032a1f01cc13655058cf231aa7b5c7511ed5540e139826d0c22504aa80c3792aa5089e04c8226a9ff148471f54ed8dd253b29a6c4c90a9d29361cf934c949329245268022a9fb22243ac50f78b060e4c95892a921ed53ee1d09560a9df0b3c2f582d2a9d70e7c18354d580ea051a78ac2931e291d6e2b086530eb5532e16885e71f4d1ece3e287b302a9531e4508770a98b083410980692641530e45087c9184152b6a568758a98304f4a0d54bf80da050219bc38925521fbc19b87f6a97b548c63554b58b1a05f2a58d2bd25714d161499344a95f043c9ef54ad8a521dbaa54c58d027a05f2a53c3890722362aa52d2a925f952663c988a0a92f0e6c1d95491871e0e445ba548d8fc60eb2a40c55f2901521e2bf9500a90b157c1b09481821e0592a3fc06500d209b2a3bc34d05720902a3ad4fd076550563a683771e76090429d82c50ec94bf61c492fc85630ddc1589414a8cb0f8ca4a8045047d516e00780210231512e1bb86d30cc61d7aa1cc60b0c6544b63708123225950de0fa81e9241150c61b792bea857182c1095429825243aaa11c4c70df61b2435853c98726160c9e49568a843190479d541f871a55629c2c3932709507682c81eb211941561b79054a8370a4c1825417a5624c52854c36f0aca42a281dc14f207540068008904a82b08d41ac540583d22e72a01c6d505a14fe60338140a7db0d3411f53e38c664e443038778a7bf0dbc95f87bf2a9d4f5e3e488a10ed94f4e2be83931cd204c49e453c58cfa38da9d8c36f29aa4afa15bc2b706b14eae3f787b4a753224c3c98e78a70b086c13692eb017219d49c28eb2926b06c449a53a7aa5a55d43bc53a184e609b4308939d80d2504a9ccc61f24754e561ff8622a713084c106806927714e1695595689f1f0e947c7536f8e06283a9b1c57b1db94d363849345827a0c229a1c12905c94cee293851f1c8d4cae091830ea62b160c9b952c78ac211743ac5015852640549618751258d4c4e1c083ac9e67041c79948738b1e0e9c439530d852a03ec167477f8e2a1dfa982d52316b54c06370876ca5fb1b9caae4337866e1daa963c29325860e743a9885aa58b069412152a38d064d7a7c7c6830d023e3a8fac70302921d827dac6d1035a0b52439c8731f6a21da8c8c57f2a0946060e58306a2ff18bc3a051359e4e228a899c8810a0544b69e4876ca1ef1db48c88170a1db065c7c950dbaad24cac75950b588be489a854c75925ca241282ac88b0f6e15944828759013a19348eb503d8a6654f280ec345059d40663a9821f06b140561bb81b10da20b4219bc33704b60b8a806c159052a4b02802c56506de40040b24fad81b23eb2800d2e525713ff605c886a9ff301cc0ed4ff58ada153a7f6c50d1c8d3f9636a82d29fbf16049b94fd5870a375c6104fcfa56605ca7e3c383070a2c027e1c641048121ce0ef887300de21aa7dcc5a728553ed6a21887300e605f2065c34d067e0d4c0654fb1869a0cfc1684fad81ae008a7d5cd7f02562caa358c2970d613e9e16882d3008e06e27d1c95d12c2170a7ccc65518c53e5614b86c926c93e4e14a80229f1f0ddc96092d9052e170a799c6b305ad1c4e3898f329f1709bc7be82729f13011422340cba5b2032c1ac4f85870a0e045954f6d87063db27bec06f28253dd6a9782e69ee306941074f6d870232827b5c29706b13cee1bb8f3a9ecf01cc4394f619bae4dca7aec95925813d66223843d00d64c5a7a9c06903ad3d4610d837700024b1c11f4f4b941e) (q (ReplayFast.packedGroup 6 0x1a40ed573d8c56177c2ed86290e665cf4ba293e92e9151d61b99474ae97107491657498e6618a42f085db0c565cf4ba2923d0caa5d2428e923d0caa5d1c5c2574997125d1e0598242ae8b060cba2865324795d165e6852317c55d0e26b925eae7b1cbc2ed862b0c52060cb9e57418cae2e2ab9ed73b17b25cf4603573f86e25bf41d953e98976159c9f48598ae7b14645fe573b86ea1d7ab9cd4312e6f1bdc0b857359dae1bdc610560185225802793c5931e4e215ab99c3a50ef15cc630483f4ae5f189421e53f78cb64fdab96c35d075954260609508ae570d9c0b25729836a06dc00385a728251f4602b87d0adeb0d84b7a568b86f65a2a78dc2231e3546461c89190ab4f0d9cad34ebb80ea3aeab93c353000219341a08244aab300ac8fc4b9587262e524a1d559128504be02c812e8ff30d8c3fc47fd871a1ff2804c55720115c96291851d1b295c3e1b0970eae4707c40f19218853b056414e49358bba24d2b90c391116d5c66b8c80b6ae3f144c291851d1bc5329e1c383830702329ab8ec5230a3a2f42b8dc5250a2631fab8cc01902315c5e1b58166ae2b0dfc1ac571386760c22b7ac36b2de9143e2878a230a12287ab88c011000e02da287c50f0a3229fa618cecd18615c3ea468166ae1b15d42bb857116dd5c2e3db8e78909b4b944265709870a3082953ce7d120a0d34953538d870a4e32b83c8510b255c167e78592ae074c8c27e464b844a192ab80c36b02c95bfe1bc876497232e442c956fd868a0cec16840ff81fe0462b7dc1e303de415ab77c1912ddd5be6a4a8440adef0e1c77456f586de313278ac1571e293a561b58e94ade701141f056f186c2059ab77c19504815bb62aa855319895baea45847eadd3048c28156e78c9a0002b72cc3f078e3112868c22f045a4342b71c5dd0bc20b42b70c1ab00920b52b6fc51d0a2636eab6ec51d0a26390ab6dc395072e4c42a3bc37728ed50de1bc959d0ec9417e28e891ca0a350dc82f81eb20a1417ea1b905eadb315ac23d56d583225b523cbc5770f2e05ba058c0b100455b5e2f394c8a16b42d491a56d58326082ab69c7b71d995b462f283daad870d1419d82d6ad7700ec16b5639ad765b0a386c3a10e1a58e298dc45f18a13f3e98d81709e730e147e742bd857a3ce27abc74f05263d5ab67c34d067e0b5ab66c5250a3a148c6f3406f80da01bca0d56cb8aae15545aa56c9a5624dca7c9d2d91f260d62b63c5b30b4e1b52a01c191032e500ab62c5250a3a2d8aa01c5c10b5e500ab61cacb15ea09e457156c192360d8c96756bf8b264c6c0b956bd8a4a14746df551587125452b5dd6bb158a09ec56156bb84fe0a1456e4fe585a61aa4a778fe4ad73144cb5bc5250a3a3902b5ac5130a4a371a38fc5bf0b6a1c7a86dd2a92562086c1ce90daad671bdc7854259871e0962b58c33b0ef55abe1c78c20ad2b055cb4a817cac2f3abcab186d908fd076629d961703b15a9608d912eacff0a4408695dd2d4a0794b3f42e5822a0b94af255dd85220d9c08693152bba0aa2b52c39302525a92b56c33129012f3e1b787b7111624145e7809d2ca1572e35f95caad573b7496f8f06ad4f1ed43f396a6ad53158c76b56a786ce043476b82ad0aa21acc3b056a5aaae4c5212cd2b10fde1fdc0b6825905c15a8e96f8758ad431594ae4884aad3f0a44b3342eb86b20bac13655758bb6178c39c4fabaaea3eaab35c38b2cd55a76344936aad37176c97756838bd61b5ab29d6832ca6352ab41c6bd2d055a6618d81cb28e62e32b4bc5eb0db95a5635783589f6b0c847da5693874e4dbcac581468d5f0bf435756918bc24f8ab47c58b0ef95a360cb801f002a050c187568b8cc61b343af56898b1655ea357c1010d5e0a7a098c38b02615a1e2f186dcac0b04a4b02552d871a54b2b42c6b32b9557de1ce95f6ad071aec69e5681a9b6558c3af567f871a160c09487b38f6605c2b3ec709028559ee1ba9623872a588ab3cc2912b9559de1ae82acaceb3b04711567385325992b38c3630eb159be12682e08d5b184c356566da62a1b9cb35c7c526871fcc9a1566987160e4c6c55667842e0d9419c534385224d0aa62c5a70bce5312b32c31b1cd5530e1c994c32a4144b61ce81cb0726160c735912d060d598e6a489491a0959867cc8e190cae32127ccc6531f3124061bd8900900b4c4c40282e69f3b0dec7ce565f86f60d62b2ec31b060d596e12c87f6acb308fc32096578bce19a2ae5c3672b965792b2ac6f71dad594e35f8e48aca31934121564fa5ea3b5ab26c2910f79592e0cc828f2c930d9c086964785ca3b5ab22c1a90cca090ab21c39b2c2959069718802ac7f0cf4122563dab8e1d7ab1dc3872c4d4ace1c992b2ac730a6c183563783960e749c2563583960e749755135870e44d29d9c38d2a5a1bc409693b2ab5b0a44ad65633874616dc2de86852ab10a763a8829d06b158c62db85bd0d0958be95892a921b558b61ae961aaa5b15eca96433785220cdab15c3691e0d58a6af292e51d81589ea468ed6ac4b06440c9820cac470c641d953c5ac3e4f1467955cb822a572ab10c1a7016a090ab0fc67b0cf23352b00c12d2c01587644d87b71dad0cde3a386e7066d586e1c383ac81f30edc07c561987020e1c6c556138ad6584ab0bc64d2ae1585619183b2ac271984b08c6cd0eb91dfe1d0877e8193) (ReplayFast.packedGroup 6 0x93420993c70e4a01547d086970d3a1f7c9ee8ebf103e4e94270874f085e18fc38e860d062657144308ec28c7f1d4c3a692931d96186611d953c885f1d4c3a7868528a6406a07bcfa12ebe03843ef93dd0d1a218c126841301ee01540f08ebf0d3a21a4763861910c2403a126c0e10d1a218c3ec880f2ebe3e840f0824d085e16962d2973c849b0934217c6ad0b9610bc2e3802d083e14841e745c78e5a3eda217c4271dd5093624f842f01ee0932217c0f70bee171c7978f2b1fa60ffc21745c7a91610a434e8fcc8b4b1a847e2860f08971a5c7f340e1aebe109c070424d8b8e17248078feb1e5e3f4a070cfa10d5a3e84baf80e1049a219c9ee976100aa0784baf80e110ce4f74431938b108a3ae42fb945505b607b41258fb31dbe112c9e68f3100da1a3c7d293a509c24d1c03f80291e11112e7d987530e9e5d247dd424d8b96078402a88450bee515416d81ed04961a7431187250b4a10dc31f802d076a07b4141824d03c2015442285f728aa062c8fd879b27ba203c7a0844b281118fe3a8874f1f764b847d945a58e9e1a2c80b444b8e9a1d3c35f86bb0d6a1694225863f11364bf46ea831d1aa11ab63a8874d058a5a5a07bc5ed0ea21d3416286dc81c30154baf81e1108a038407b86a11fcd18662f687530e9a0b140d2900f1d8e11e433840f7aebe07b4125874f0d1503860f08055108a5d7c75c973d0c32219c9ee8ebf0d5a183c07b8ee301c23ada07bd73d03c25d7c2fb8eb900aa211430c886310ce4f7475f86ad0c1a4e2ca2a82db274a13842fb80f702a60c047a18f2329663bda356cef101c23b0a30cc1e100aa2114b9e85ed077a5d7c7d0820504061d4c2a5875106ae150429c874d03221a7430c860d0d5a402c7e8846f0ce221a47b890170e625a0a30cc69d00aa2114b9e86190c1e5d9230cd73d0c323cbc8055765ae7a07b4125874f0d161862bb1c8210f4247eabb0c02d23f55d7e7d08205200d5d76b9e860f1ff65d7475e823b0d2a3fdabaed73d0c1e3fec1aa8343013a091479786991fb952ce03680fb2965514e3a8874f0e321c6c27082db28a51b963729026a8a7514c9d2560d8ea61d441df960c9d47009c0148ea2aeb7182410857559fb23f042038e98aea703bc7f9468f8ea61d3c347574b9ee6018c7e2468f8c1e1a3a101c2031f415d26306868eae7b1d4c3a88191077a17b42e155c58d2e402a12fc25504bd172e2e585c91f6d4ad630081e30e964ad403c555386ea1d82a3ec22f270d51ee0088452a86b0c7cae751378962194c8044f8f8c0a184410745d589ae17543624eeb8bee188a769c67b1dd12efe1b6865520112d063a78f8e907f15dc2ab96be8fb70de42b49552833f0ddc96090190d1103ae075819f20fd1e9e3a595bd0f4e1f6a3a4c7490822108c9354749a10e102483f40e581ca49ac20a924e833f107492740eb8806104483a40e587ca10245df405396fe181c07583ff0c6a03ac029873307fe039483284112462512441f40e583c21d2410382012462478c90684090c0248dc085947d247a430c0cf87cd0d1a1d2c072910081d7014c3998b7f01d641940a5c03f2b8903ae399883f00a61ccc075923108565122075c73300ae052c075920c8297014c399872f24824c8c31781fb23c6175c0158eeb218651f49cd92370d3e48f2075c0530e6603ac3cc868d27164e9427086010e6607a43a593ff1d92052c88040eb80ae03ac4108b41246e51f48618ebf804e3b4a5a0d3a509c251ec880806d02ee054c9df915481d718043f080eb10be44022fdc02b0bf503ae03687e102ee07a40a993ff22aa0b6c98e40538e6648b4397924101d6419475f88150f4200b489b91fb241a2d0402b8053246246a4a24862f26452d0603f81e1168147ee02a8ed383d201fa41fc151235113be41f84ee9683054499191a88793054c8aa40eba26e1ccc3979241245a1754ba9860701d648dc07490c308b60f24406881527161e3c76991fb168248c40359434968300cc34c923f274a4834991806903b61eb48d4824b220201842458b40a74b18049d251fb89c247bc91884e523524c8c906947b01c64402769c1e1040e47ec8f140eb96fe181c21d8635226e1cbc3999753245a078410391e31da608b407551378e6648b430383ff2e9142ce20a8409249d2efe92a840324d505760ae85df0e665d2c8324b7faeaa05720d1c03703450576b9e862b0bb61784314815d16fe36745df89792d16584c6868d95187e364408a819b014e195c89b87a521652dfe0ae862b0bbe176c314872f05162f64b45961317a22dfc5e686572521057639985e10bb6177cbad922d247a478c329865502b95d6e39787330c52177cb9e828b2ea63652bacc88b1d115d5e3db9430aeab1ccc2ef8629245a181cba4c403083a4194a36923081d703ac861573d8bb6178431487330e5e5cf4ba49754a6c315dc2c993610ed95d56b9d94752eaa0a1c62c5755ae76060c291851f1c915d4e91684d724815d0e29e8598a5235d0c9485751a29e054c830520ba0c247840f2920aae9f41840f791e0ae93176c399974924795d3607780e908fd5d26ba486290bc2176c2ef974c972315d45c8574d8caa5d1c9f4974d18af315c28e8c54ae9b148c28f8c74ae93176c2f086290e665d240c186550ca65d34a3a852318a15d36a3a8f98ae93176c399923cae8b))) (q (ReplayFast.packedGroup 6 0x38601b83ce80cb15a4aa94035809600a475a90b8805300a42178f9108e200a421780e1006a42dc150973d0bda019416286771fd63c4c26d84c31fba1724225860f0c2218347e2974b04063fba261c029085e038401a90b7058a3fac2f686771e26136ca4584712e7a1d3c30286251fd23f9a238c029085e00d4b9e80e1216e3e441628feb0e5a1ca47f786071fb910de428929c885f038401a8eaf292a11c41aa8343108d0fe61b792cf1d110ba621692da80531a8401442038d4a4fcc43a86c4805300a401a85050872080c071862284071a647fd4029806a17b4070820305d219dc1fc842f0c3200d4b9e85ef00ca3f2478686050c1600a47e884371edd10be01a8203093e16921fcc2031cfe0fe43508e8685d339dc10180352e7a0ba430b8f8c85d3080c26180e11f2e3cfc7c680352e7a17bc032860f085e3e6c21b8f68840700d4101973d0c161a848034203806a5cf42f682e904061a6474386051d1d0ba626180352e7a019407086a10d320ba47fd900b1efe172c3038f3f0ba2406c013881685d300d4b9e85ef00ca03843a786051fee3ddc79f8ebd004e4f6417445d1a1423b0a217c0350bda0384013842f1d45172e0f48f7e8b8f52648c84505a91600d2261c0350c9a038475783550686091407080351d5e02cca4a443784aa0ba201ac0351fb210dc1fc9006886f00d47ec8697203e1d4c3a784c285d307a402a938281ef141497980f6806b172c3a9874f0b8e254480382e9086e1ad42e3803501c20d541a1874f0c46174404e82450c7e00f4aa1463f8d361ab2311c75306aa0d2c3a786850d16184413645d1806a03843d685d10c4607d406e8e728c4707ac01a45d183d63ab22e3c699203d10be33b8eb0806b3f041748437076e019407087530ea21d343a781910b8e00d421785d10c4617842e58459179a2f9c48b891317d20f342e1880d0bde1894302860717ca1a4c327901b0dc62162311c42f0b8e0ba421b80e10e9a188c2f5863f0d363fac26e8bfd0ca62f7a31fcfdd1ffe116426e8bde8c4710bc2e885c7006a0ba421b83b700ca03843a987510e9a1d3c0c886231fba11645f3891712262fa41e6864f0b86203434985ef0d1a3fec42c939f0c1a3ddc80186ed27fd188e217869b0b970ba47f9442f85d23fcc2e382e907ca019407087530ea206442e585eb0d6e13645e8891f085d172e2e382e9086e0f9403280e10c7e172c26e8bd1087a188c35ac7530e9a595a31fc0e108b6043c5ef45cb81c2403c79f8ec68b8f171c79294b705d23e422e3cf250b96171a311c5e100ca03843a987510322403c31185c30c1618147bd90a12015188e26b891e8b97116c22c94b71d62038479f8f968b8f0ba421b80e117be03841748437122e01945e683e50ea61d442a08547032210f42f085c30c4a181c5f284fd0a162f82217d72f0b850ba607086b50c7e17d4174949f0d6e1c9421793971e4910be17480e1293e3c2407781531cf50ba631f85f50d6a10bc1f280650b961f442e3862310c64e2c36080ef05d239ea3e8c63f0d6a1f443ee84d701de3a4a3eec6b5085e0f94360c06501c22f4407784428d6b10bc35a90068d6f17ac40f46b581de07d474c46ad83ea3a2a347c7510e9e185417a871a8cef011ca28463fa00e10be2f0868f0d5a12e4217863f0c4a06443a887530bc2170c3a7868500ae1f7443088670bf20edc032874d0d6a19e433b83eb14ea298445288190d821ada433c74d1f66402c26b8a430ca62a42430d0270e5e408a3eec3e50a821d3c2a386e109c613f43ee8aa70cf2299a31fc6ad0bc2207c0708633097210bc303863f0d1e4e4434a87dc8c7f151c2a083e509fa403c7d7863f2525207e3a8874d0da91f7603280e11f66402c80d802d0ba20c0440c880f0a0a3b4480b949f1e391ad6070874d0e9e296c5608a970ca63ebc26c84d71e32527c80746ad81ce03b407085e129c20d2c1aa827300ca1ab47618e9d04ae125465c46ad81c21784a70834b06aa09cc34780650a960d0c2a085390a8e1ad41229183000e22c4356933d1f661f7480546b5804e03842f094e106960d5413980650ea6152c2a085390e9a151c21786352a7a4d6c22a85ef04521ab47bf933d03d21e9a356cf5f1db207a412a8b928d1f03bc74c463f89ae1ca42718e40885f1d4c3a6866880cb019421783ff29165d5221bc0e10a9614e423e8f3f08f5019621780ef0c7e03bc21b842f01c217b4b9e834b06aa0194034826d00ce1d3c345868f1f8a1a647e8468f86960d54136874f0d160ffc34786ad1e6e1a6479e46ad86960d54136874f0d161ab47b986991efd1ab62a0874f0d160d2c0be86ad1dce1a6477846ad8e9e1a2c2a0834b06a2151c12986ad1ff63f9c303848b061e141c4bf46ad84a615042a3849515f604ac34c8f9119a63f74a4485068d1f102c225443787fe10da07cc18b01f118fe31f841508063f1231fcfa508123ea230cc3f901c25d74757442f885e0ffca458fc0886f03848f4442f883603841fc841d1d0e0ffc03591e887f306442f0960c81c303840fb8fa0849b1d443a786150e3103860708f8684071d4c3a686a10d3a3a0c1fc8e8a81c3080c0708e9881ef1cb49bd40e19f421ab4baf80e10d1a218c126841303c203dc34e87df27ba015475f87530e9a172c21784371d8e1864807442faebe0384346886303c2) (q (ReplayFast.packedGroup 6 0x14744fa4589a60e1d741bc86da8ab7030488c442f840e06ea1e1c84d002e0f041de83c3085e1d342b489c90b121f6c31186c10a9e15bc2c2869303062334acc807b01d24c3c3d98a5b154e23ec5068a971386156c1c297348f6722f41c987b31362291c53f89f906ce156cb1348bd91a6237c45e88c70ab6268e1b3963a8f670e4c3d98a43135a158cb9a47b38256043c3d948cd919a28dc50f89a314460e4c73f4693802e10bc2b486930c47150c78185988b1316242da85ad077e0ef43188633097a188a4e4c5690e9a0f041e189c88d271d34349492f8ad214b62c38598885f14b43a7801713d214b42c3884d0b3239040c183bf077a10fc045842f140e0a2c497442f909a10ba311c08b087d14b6296884d0c4616ec2da8685085e295453a8ac1094a4da2296c84d0c4614b42d685bb0cd60ef42b383c1016611f2311c5bb0b5a188c25d86688c47005c31189e99e061a4a311c02906aa0d0c0c184bd048227a414489468b130efc1de85892bae110a2c4c84d0b12188c349874d1ce5188e00b8f028b1321341df8021002e39ec72085990b0a162451188cd028604ac8dd862323853a0e2c284fc9cff157cb9a4e7b909a161c72085989ce710bc5184e418ad2146451849c982ae27225e8c6530caa252a5e6c58509fd2ea61cb939294df1464558484d909a29ba2e9c5d328f929be1df83bd01c9293e2b48a498b0a1662513c22f00f127262c4854e909b03bc42648e3825204b4471497f8822109c20e9246923f100c207906a909b0ef41df80ea8d270f041e186928d5b15dc1c597048c47162451b8a1b119a122c244954e8a5b159cad045198a5a146431183bf109a1ab42018fd6909b188c1df84031fb11ab61df83c1077a0f0c07286938b2e16542a74623877e0ef485986928a3314b41df83bd0a321ab4311884d123e105421092470412489248fc623077e0ef4922841b24ca0824917484d8a5a188c1de84090806103c9288209244d188e311884c922f193443a49138b1a0612356c52d07fe005c007808d0a3214b4356884c914b10542019076909b421c1df884d080241fa426c3bd20e91ab628c852d0c47107431145198a321ab454247d18fa250c23ffc29306ee551a3eec84d1d991bb61b996428d5b148c2964621831a063c19c45198a5a1464310465986e250d2310c6ad2c52127c3aa85bb0b6a16b40108017001e16fc00e89b901da000c3108a490ada29ac22486b70c9a19647d1824323ae00a44c692c90dda1e0e3da8e788ddb4ac49549371232223a42c78ab68d6f15943ff8e888c4303bc07380ed093e14b43aa85bb0b6a16b41df85bf077a29ac31086b71f4619ac32a884b20da4924884889108261254371c8710d451ade53585b50b76127c29683bf077a1e0c0d292c5131a1a245e7864d0cfa492c43786a3082641ba310c5ad0b6a0ffc1de8635124e188492e452d8a5a10bc54286e306de008400b800f003a1adc25c8a4927523c1a35bc52d085e2a1408787dd0042003c08c916a885f1b8c35b842f06de1ab452186ed1006060c0c089f51cca237a43ad3a91d11207e3e185f186e20a4c1888e7c8a5b1f742b285f1103e14b437183bd10a21edc44589051d1202743268861897211fa40fc42f103e2144376c7b71116241422f8e888be3164c2b985f10a4a29ba2f8c56f122514b63ee85650be221842c9856f0a5917c621788510dda290a296c3bf0786164c2b88575148e17c452d442f90ea10bc3ee86930a5a2a1243ac8a509721b8a217c917085e1f742b288751226164cb858850922f1f742b2856f10ea164c42887b71cf20f041de856f0fba159429988750b2621444458e890c9a1edc482809d090614b62968a4290eb22943ee869310ea1b8a452c7dd1149244e1df83c30ae215cc2ba8a670be229e2217c7dd077a10bc92a48618a4a293a296c36f0aca44dc78386530a5a1ffa217c7dd0d2621842b283bd1f7a3f0448992c90ade164c42887b7111650c44828e89005e0ef41df924f0b7616d42d680ef01ce41d48858f5f0d3a498492e842f0c66498c0f0881692271f7434986e30eaa12e42b64693914a165c34948a5877a4952430c7dd0dc6218443aca6b06de15940108017001e007425c95331491218655587550b5a16fc1de8a850daa1aec92946b7896e1ada3eec861093e1f7443a86b78ace1ada43ac8750f7e225434f8e8890eb39e452184a514c11f7624f87550b7616b40108017001e0ef400e88750cd229243ee865324bd21d62dd85b50b5a16fc1de8a851cf21efc44a8e89109619348ea8fa290c3127c1de881f10a21edc4458861120a3a2404e864d08fe39e452148678a26147453f486186de1edc44592c71209207e2b2851d103d211e25584b11479207e94e8a608dc71b8c513851d143d1f7622d845921511f469728e888ddb1edc445943109ba4ae2371ca1f06de060c0c089e9119a0e14a468e788d8b1acc08390048d831d3c2c392c88d6f0f041de95a108fa193435ac09d21511ab626b84d920091a4e1de8fbd1f821654964463f919a4dcc4e44623877e0ef421184112489186639a86d68ba300e47c442ef85de517a2e5c6410c8a09ca2d2c5a70b6219b2282c10f1751130e034944088e3015c0158ec488970db432a85570eb110be3b98684879f0f3c60286211be50f3e30f861d17a9080e98385690309) (ReplayFast.packedGroup 6 0x4c44238a0d11791ece33c95128ef30e54287471f86224d2a349c5751db919c61c88ed28c7f0e5c97545bb82521ab2007c1830262003c42685bb03062a9a2ddc955143e12e452189b114c116b628e87b28a1f0c449f844a78726308223dd1df03e2078c90443c186ea58521dfc5b50e3d0ef61cd8778801f003c1df8693001e11ec1df884d128e02740c1813107820ef42ac836b0a32059c51887b50ad65b64958864d00024b242b7817f0a4a18fcb3d8a2a877f0f041de847d0a1e11fa00ec36b2901003e0c18131077e129c1df884d001e007405b88cd21a90efe2d683bf001e0ef44a58969088216ec8fc808b037116ee2dd85ad0cda252c338496992960ef41df843f1d5247e42dd85ad0cda19c600783bd003a4a0c05b8a070ce243524a5c183108e04c223dc1830262252c29c874d0b7616b433595a108f5252e073874d0b7616b41df866b12961d344c184b912d1260e24f884d0e9a1d3c4a38a31146e060c0988575177d252e7e685b506aa0d2c139900b1dda125412b89828ce308cc4a5447b8b761d342d686710a7211ec4b48fe2956f0d5455b4e8b8cf619e44c14e87adf647e251ed1d103d2412250dc0d52951284eab497210edd129e2538a3d095a286a253c4a3094e284a73fd09908b6448252dc37114b539ee11790ba9ce747fc0f591d89c830e347744a27a0ea289c83f4bd183e247e252ad6a32ad122f628c88bc8e4f490491d87272485289e202908c8a1f16ec2d6850f0cd925a65e889690cae295204fc09f0f9a289a560c0b91d652ade014824095634954935840524fd2aaeac9959095170dac11881668b6b16ec2da868515620f0c098801715562a2a558c3c30a4a04c2555c3c3154f14740984a9b8a322b02542c5750aee23ea4e9c375076526c632b8ee48a1f15ac335402189623ba200bc50f0b7616d400b868926ed005e2878021002e0354b49886a933b0d8c783490d90ae2024471c361262522ae1ae93128ee71f0c2dfc7b72b4d143e87a839b127a143a2b6d5971dad143e1cd88ab07660dd42dd85ad06e619acac58591077a16fc2b6974d077e0ef428784b9087d16fe486839b11560ecc1ba85ad0b7e1b741a0833f0e9e008400b958b028626342da92c90a1e1cec8bf87731f1511ee1e083bd093e11ec42348ab8736008400b958b0286263400781170b6a0c8ca0988ab11c6144c4e948e391c615644ce85131361267608682912c92078c88e490d8736005cac585bb0b6a16b41df800f077a1a243bc890d06463de44ce80ef22752676aea850e921b0e6c01080172b16050c4c6800f0b6a4c842dd86890ef2242400e80db0b5a0ecc1b98375037a19ac4ce88ab121a482c82885b50b5a0efc1de8635087e12e45e896dc921b003c2d681bd077a03bcba680c5108e2434471919e933b4e24317850e927b0dc4493490d933a24340cd893c932b14644ca4a6f87560612533c12b14cd29aeb69885093ff128c2c948ef82fe149447749d98cea125a490c3a72b1524261b8831f292d22ae4558559121a24841c59735121125bead3896e8e3f0e6c9b587790b161c7a4dcd3032b4d26361d083190e06582cb114961871e5cd2493c31f076523a60cd88c7852259223f3d01d07651676252844929ad1196252846482632a9c09889ff06c2516c2ce8ab7070e0eb43f3880313721edcaf28a848b3b516c098859d118e008400b8185074e4dbcb49958b13b2447c0968a9a8fcf16742d685bb026227fc14582830512249c4c68961034a0ddc10d82d504824b34367834e8b3b04c44ff87e7064216723f3c9b90fce0c6c4ec813113fe0e041b096270abe2a123f3c13113fe16761458926826304c44c6859d0fce0c8c53547e78b6a16ec2ce8131131a39044dc8367118e2aac4748a6b062e27641488389055a1f9c95487ef25fa53b455b8a9b0b165a72535c281124d23a635f8a848b3b04c44c68e41118e16ec2da8021001e29ac344867d022e45420ddce8925be55a2098c59d156e29ac1cb8e41118e008400b800f02fe23a42c0813107660dd455894310f6a4ac408b937313b24dd454d81430256447a098ce411cf60ec42ce8ab702fe23a43a789b9118e16b40108017001e04c418b9375124e06ec54d814302563bf488d81e3033644744b0821b05dd04c60988aab1c8226e44ec82912b962a12098ce411cf6167455b83971372231c1df8021002e562c18c8a9b028e05fc4ec812d11d20a4489184e3026116761cb8e41137229bc0bf88e90b060e4c2ce83230632249cb3f89d88b3b39044dc88c707660cf41ba8ab10aca5ce4b9a812302522a6c2ce89d894df29bc55587670e8e0e5c72089b906ce231c2da80210b7e1d341ba8e73124e583c4ec829f0e3639ec148838d0dce3c841ac95d32d4d39ee010800f022d39ce0f08aab0ece16ec2da85ad0c66187cad8868525193906553831f06e20084007811914de288c1a283b2954f2aac2908a8495234af47324a7f86ba3f5253ac3a525d5296e18890f8948f0d8c7ea4a238d9e0de416946e985221ba40984a0d87820ef433380b325f525664ac8ed48fc71f8c0b24a07a4aa117c86a49f986c64c4a4fac361271d27a691081e9211d27261498311135b0e5418248df8642069416a48cd9426029c4a348c7821e2a1245ec4ab14e91ece28c8a908d8307f4a094693877e0ef4074843e8c47)))) (q (q (ReplayFast.packedGroup 6 0x3d3a0aecdf91a4e58a46f54131968e2c34b148b3e8223182c100939c81f707bc015881681ef01542fd40e1915222cc13c88ac81bb03a411f409f813e19f433c8cec813f38c433d8cd280c300a47b28fa101ba3f6407b900700c214e479280e11f8217642018ed1101a4e2c07d8f8700c64e949f984e10222027c81340fb9f4203747ec80f7200e018429c8f2500523d940708fc10bb2100c768880d2716057474c84d926b203eca318f490262378a0aec0291eca07941808f87204e014c34740e1801e03747ec80f7200e01840f08fa10bbe522481385391e4a00a47b287530ea215042a384fd09c6038451085c30c163e1c0f28e99007e0c340a78f4881c3018406e8fd900523d9446981e31f0d018607b900701ba3f647d085410a8e01840ae8733022213f4070841108063a647e08209007e0c320aec06101ee401c06e8fd91f42104474c810b841218e2070cf49204e0d2c1a8841111a63a647c3830f04120b7c5dd409f8ea21d3c303871880c303dc80380dd1fb23e843a7806109c2044404f8f8703fe09345ed86e517ad027e0078fa101ba3f6407b900700c204443a987510e9e038480f8605013e170c0858a3282231ccc2719026821713843a8874f0e321b94514409f8c0a00a47b287530bbe176c7e0809f2025038633a81bf01ba3f641aa834b0e9e09bc12a825f0cf23302030c0f7200e03747ec8fa10216038480f85f900c220843f080fb1f0e018c42240fb8a82151c9ac84fe80c34e941f68f8700c24d647a440e1801e042c07b900701ba3f647d080291eca1d4c3a885410e9a151c30280fb12222f649ed85c3204617142ef8fc102223c940708819274a3e1c9ac84c30a0e057434740e1806e203c99b80e10d86068207dc02901f63d92085c0f7200e03747ec8fa100523d945e980fb83fe08247c38e99274a00acbb140f781ee1a5c80f40f781ba3f6420785f51f4200a47b287510a821d3c2a380f71f0e184407d888305ea518c39887231d32408c27081f31cda4f9c43440fb801e1d443a980dd1fb203dc7c3939f081e186c7d085410e9a151c81384fd09c61cac6f88def0e6e1b4435985e91a42378c7e084d509b2223c79282910a72358418d8bd281ef103c0148f650b9a079c03180f7204e57449f393f281ef018c0148f6503ce103c2fa85cd0c1a514c3928eeb038e218c16d938b0a9503760148f6501ba03dc80381e711dd03de06e85391e4a078447a90271f4200a47b283430e9a0d4430493db20460b5c15380f71f82137469f89a92c1a176c80986a50bae1ca42ea88790f1e19540d140f7801e3c940148f6520460a9c1a8834305ae1d4c3a885df0b86136c4d440dd91ea409c2a0834b06a2151c06e8fc101ee3d2428084e711323e1c18782df1ac2106c20e900723de3a6207bc0dd11ea409c07b942d200d03de0148f651f8200dc7d087510e9a17cc395841b01ee4e5c9bd90231e4a219416380fb0a6e0104b43848281bb042c304900701ba109c21097531d31037647a810b0c2e182434880291eca401c2e680dd204d1a4681390070e563e1c2a0834b06a2151c7a48501061e139c16f8d81029e236439b410b91ea409c0148f650a82151c42e90070b9a042cae888630d1a1a447a48501279a22647c3469191ea409c42e900700523d942e6810b01bb5744431868d10ca4cdc06e8e9900523d9481390070b9a574443293370056068415081531de63c9206ecfa100523d941248f871d723a4477d80dd1d9d042e42e9007084e108474c8ff300d651a4085901f0d22404a42ec7530ea2177c42e933291eb184c47a946d1d3123d6a2481511e9123be9928f8691b351ac79248d3801e064c3a98751081e100c8038fc10c16177c2e1454b8c1a1d443a792e10e4613841f6840f00a6401a29cc1e100523d940f781e31d32130c7c344839f82404c0148f6506aa152c1a185391d9e091c241823326352336087816280df003c1ce821b05264b0c806815b2e4e570c011806f2bfd22f61a6833f059d02c600780ad016114160868504916f22dc5fc851317ed22de28e850d17fd219eb6f8622909b003c2f395da8b47003c2d18002908f002c9e747b3801e1c3479a479781aa0612311cdbd0a1a37122dad19125564dc2276c8011cc90f0e9b68016877f03541d19318826313b4813400f878604c400785b526ee0612098c3c3001e04c41df86228b5b043cb804519874653921dfc00f030a04c42ac81570a321d342d68575077e15ac964858d10cd16b628e8a968a3316b4098450f8b0e1dda1dfc8472dee164c42887b70cf25214530401786c2586a007c84d117a060c098817f002e2a142c9884f2552003c1df8519153623d476e8b9513290efe42688bd030604c40bf8017150a164c427882d2552003c2da874d141a0efc47d88d31dba22dc9db80b90f6623621dfc84d117a060c098817f002e2a142c9884f25524ac428783bf1dba4dc453c450f909a22f40c1813102fe005c542859310a21edc42792b1001e0dcc2da8397276e086c31f8b9501721e5c0b993732b4e048c19789e31386059428782fb029a038c7c043bfa55226647458a12802f22f42da80170ade4daa00bc84d030604c42c988510f6e213c958839b002e003c1b985b526d60ef41df83b30b16296c17a88ef0c7e25bc1c7937114ce05c245ec1830ab204c2426c00f0306) (q (ReplayFast.packedGroup 6 0x1866188861891530b4436282ce8c3324a448585c10e9e16dc38d89310dce409a012c5c10da9000e0068195002a065c00d802506ea0d6400080030c9a1d8c05b40a18b5e170436d40258c3200940ca8015032e0ec40504619804a22a430c89650aca0dc449b81911342258c0bd895d1be2214494e894c93430dc42d785c10e4a2f4c36b92409153065400a8197014302841ac4619804a26840748191046239ea012c9a1004a0ec4b6a83710c3223f475689368c335b547498193032208bc51e4025934216bc0c9800d032a00542e0819703220d641d980031f9629840c1809d004a22a4107831d0c3206447b19021045e2f5a454c9290a4a2492012c157001a00541918319063e22a449588fd004a242c483836b0e8a241410b838f2c9928b635d8ab9137a1afc54646bb945a26a435d89ba934300044d092d89d6303541364b41a28e07ac8b749ada3c208b486049a186e2064c0068015032226840f083b108f626b475880ef01c603a404683ff087210cc00f800d022e064c75b819b1682452486e913f256a452a75bc193032247e487791dd225e474485591db0916094c02d91869d630dc44d083b1135a3ab61d883710326064451e801f001a045c0c9819b03c607bc5a0902e935b05fc0c189b5135a3a3e29289ba935b22e42de85af002a007c4d6899b028219ac09491a2945b1af43618a8693433a3c749837103062684556808b0a4628b24d0c9a11d47159474ed5c91d11268604581831342148c4da4e8f832606447478e93925615941b88907076205fc0c188a9124a3b5c2bb87b50f7e4ac444a937325a2242c4d689289d1f0ec41054e8b832a065c1b996ef2dce0d6254dc66706f65bba4d3c193002a007c0cb814329d6051a3bbc5bd0b6e1dec4d38776935b064c00a801f032e0e5454d89ac9cef2f3caf14df191161edc1b492be9bdf078c89f49ad8326065c4d64de3870a0e1c47b4d61979e226a676c3811a41285e1489554938f064c0cb839f027a1c2418749a7874a1a224c3cced1d8105ee0bd810f02f6247608689a882f7060c0c0891d02f626a44f883670302261c4788969286223dc3db886510064c4c45f4987951a25de1c28954923b007c0068117123a267c45c94850f6a1edc958880312ee266c9b98581134d25de4328017138124760bd83672bca1edc401891d0d86280c73288f0923b16bc2e0817b0dba45e2464c8c9123a457c20c9156923b101c2069158919340d48198401206d0b762c08d6082f70b74006801f022e23244bb818313e2043448e84bd143a16bc00684bb07c603bc0bd9149083a40c248ec3670ad216642c28fd514f505ee0c9819102f603bc39a820f051624724bbc51f0a1a0d9ca4087b52562261c0bd84bd01ce1acc50b967926e2271c6f18976930f15a42cc892f0ade1614551937313a2298c75993710172261c6f1c39d2b5123260c088db0ad2378c2c28599097a147c4644de38a1a23826ebc4b70b313586224945c85bb0b744d7850d13510b762b489a90b0a166425e851f134105ee2b485bd0b5e1d74a9b84bb0cd905e67cf81950322322c6b08dd7133e0e040bc92d90e9a3d3c4de856507f25c3c326809d0466091c49b41799bc635846458dd7133e007c0068117074e27043a383a312da0e041b0819302f205ec4d4810f290a44fc88f90dd0f6a0b74b2d4de39916358400f800d022e00540a088b90252447c08789a89baf322c6b0801f1f3e065400a81971bae0d641cc8141117204a48d44dd782fe005400f8141117204a47964d61821a007c0068c8b022e4552690c3672c4d33b644a88092e59322e006801f032e064408c82ce97af258c5e9c9370d7a25925a0c10d126d2a9e2bb85830b0238da54dd67d060d2a5e19d8304950b1294a894a798c12513a533c1cb269529860ac815b00462234ad44a43a33e45340a6905c923f09cc2e6826c914b25fc452891f20cd28de1cb8371076528c66468c7b295e322a2e1c29300de1d440148ab70b860b42515cdd702e128a63e18a218f6e521250fc22327ed284e37f86832e652836434877a940f1c4438584c293c70e1c4e1d52113334a7c00b484d843621324cac21b2632213613692d7109a08fa3f1c3610fc6005a4c1c1072ead25be2c5877692d30e1c4aac35d0aca589a4a5d2b126e1251e2c385690ef621a43be4943aa124dc2488c35d1cc923ee1b0948d290123d69ac8249087923be1798f5291b300ac0f280551e2e515211ac23504720d62469c6012ec639b2447c5870d15220e3b085330a761dec96c85d4908b07a4422487d9d5e5b5c23f487986f63e74b4593070cba130a434c60d260e190409048658e06399a42ec07107ed216e320860f09852046022885307c6203e2f487648fcf190c04b8452801f003ca1b478f801e43b2398c00f1f251cae00795188193003c0644713801e216a37ec00f1e691b960078fac8d23003c5a040cb801e032a347c00f202917ee00787128be7003c4a145d5801e21f22e6c00f2bb5170e00788108a97003c37e4547801e569229cc00f2b3914de007954089bb003ca9444db801e4eb226ac00f273d048600781208987003c2e14023801e008a241c3710fcd10be035946e86a300f4217434ba66e3a42180c03f07b9097e1b18f292571093696f876c83e7224c3c995a683cf228c0e3c8092625068e73b802903de) (ReplayFast.packedGroup 6 0x2a742bd88fb12d2005c1fc825f1002173c954876f2aa218f437786eb108524ce4d3830a8e3322cc1c3871913862a7a38cc8b3070e17042db871906c2064c0cb81910aca278c12f87e30d661af408389af05ae0cec0c0968c91672af43fecabb06c222cc4018e650ff922ce44594f515251f963f28aa313c2238c40092b11e161ff60c088f68fcb0e1c00b880125521f94a9089d129ee298a3f2ca9d1cd2276a397c80125624aa448346d786c63992115c5771455080e2ab836315222122070c98706665552050c57726e5019611580650006080c0708a0101420c4c4ed8a8705470e0447d425fa9620eb2101c22b0d66019400185af0b821c9410186d70626097c1518a032572271444492b126e616044f642a386c20e141d6880110064ac444586b3257227749b9858114e1097e12f87fd1185097e1b0825f03020a8a12fc8f104be22fa151c2a32626200c44592b90a4a2ab210bc157042d0ea625d892e840722cc397874d0e4a08ac032800301420c4c16082030c9a000496c891d00060ea41d288fb130a09ec4a943a9923a064c1d48361075a200440192b125521edc49389070fc9249ea428a92920f3accab395689167000c459472f8006060439781810b5a1494499422b8456249c48381810b5a24ce4ae827b131124a61cf8193032e04f47c149278a4a08ac48380e112c616b413d898e923b0e141c088be845708ac483890b851222b23f2d48511b508ae48380e104560a244b1422b920e01941158313001a007c0cb819102320b5c1ad83999cca200440192b10f6e52144e693730b022972115c003030a241c070839902ea149c290822b143a022c73288030f6e200495883851d2a058404e81650a52157c51f84bb0fca05ca483c0e100062804459c52113e11ff60c0872f8a4a27ea2d6c193032a0e8c75840e181c20194190817b000606121ccc35d06be24da070c06501c2064c00a801f03225a4c507886b0e6609e6071820e81c3000c070422b92c614844a942178e9e0e9c96c4175821e2472032c1752daa58942db85af00c905d6b1296d50006064c0ca819101c605d400d826d07465bf40bd818482eb038c0018193032a1cbc0ba8c8b067609b400d4175800605ec0c28a0f01c358cc00dc01b12660a244b9401b84fa0a0c49f400380060e5400d80e106760c7c0bc821681c3006c0018397073603844b58997157609e4498831d2daa022c2938a3281c31704001839b072a16dc38d821700360e5c1cc837f0326005400f822b063a050407085830b5a240c49486e702524664129825502e916b60c981910b5a1b9c0948619a312078c8cc45ad92c609e44c7422b80360644001833b032e08aa10bc01b00060e5419d8197032224e410b890b063a08ae167800d003e0462012c5af0049085e1ca839704f225c2032c08b0c61006e001839900360e5c459827d1159006e00d800307360e544f0833b075e05e200dc01b00060e5c0328933072a0e5c4b8896d0e8e04a410b87c32b65085e1ca839712e20a441b2837f0fd23b8419c406580060e5403282170456276c0c182a38a4a2752115c01f072a00541cc81410b820e6c2db871b06fe08ac4dd86e702520ebc8d3422b8e8e0a44b33966d12c5085e03287b700060e5410b817b0f6e08ac4da95e5150108ae3db874700060dfc30c822b2d3e26a2115c5530b59085e4cd95e5139901960c980030b06226c1bf87c302e602e41bf87bd0edd006e0018397072a0e6c1cc837f003601944b28abd137a23c44ee87fd132101960328003072e0e541cd837f0e8a08ac2bb82a3138225ac4f0899706d2085c14883390f864dca151c22b00060a8c1ca839712e20e6400a801f028204a41d791a885470194115857705463b723dec25704aa43fa151c22b00ca000c1ca88a10f920a8c98a899a854716fc44d422b80ca1d140018397072a0e6c1cc837f115a22e447b88bf116615d4148822b0ede599c44d422b8cfe2352032c06502f6000c1cb839507360e641bf895d156623944ea89890ffa26d200dc6b3001a006c001833b0ec215ac05b8551003e047c1cb839507360e641bf8619045627044f0899714ae2a4c1b28291042e539c05381150f6a3a843fb422b803e003408f82a31172266c4d280a704565c5a151c74706ca0a8c46788db117e22cca738291042e1ef2151c3650e8e0a8c4c289cd147e085c74b42a386ca1d1c0c8890712e2272c10b94e7014e04543da82a32135241e1b2874703220a443fe897d2bca045405387b52c06426a3fec2910e8e599c3e193148c33000c1ca839b073225ac49b88ad1272254c28dd5e50457505c3da40658d66000c1ca839b07320dfc5168065045625ac49b8963115a24e44ae86e729d24d0c44e422b945a000c1cb822b04fa263a115c6b300ca0e5c1ca839b073218643fe85750456146c4d4422b86ca1afc4c2822b13991ff64e086bf1525186655988e513aa262430c89b48e8723ac35e88b88c330d942c1822b842e1ff2001c0030c3208ac2d785c10e9a1b5c51690228457000c49383230456253447e422b800618640bd892706460c644a687430e9a1d3c0c88907125624c4492890b06d2155c148838d1eca08ac11787f729f9249e0018343076518660018343124e000c1a1874d0c320c74a01461980060d0c3a6940300061864001894d832606447c381e31ec9))) (q (ReplayFast.packedGroup 6 0xdcc11f80b314a20274b77864d030e060c55641879db629c2010c1950322006e1b9823f013a5bbc32690a8802b1bc40ca8191002a5bbc950837b00360644b77837b1406065495081872c5227c200ac17b0de206540c8864d002a085c19d837f047e02740108a9b050618644be42178c9a00040ca81970042080e3a6965e80430d3c1bb8187050600344c8898903e63a2200fc64d07f10056326817b0de2080c04e80152152280a00ac23d0c9a00040ca81970e9a2a6c1ac89eb06fe037c2b180151186060410b89fb0a1200845044015832a065c3a6835906fe25cc00a801f02d61bbc35d83a1138a0504a1446ef92e603044f642038c9a1bc40ca8191047e0dec1bb8a031d46267a0bdc2030de2064c0ca819102f60dcc2d6c72f175105ee0c885ad02f6280c37787570f7e27ac44a80b32ca23a220bdc8c3032a065c3a6837b2dde19340008359073a0e944e28a09030a25240bd8a008eaf0dbc37787bf112a3c1a377c565032a06444828ed7013a4b2c4cf42038de206440c983610eae0e143778e651002200c95887b7179e1ddc1019299029e4a6a3bbc195032e06443a6837b15365bbc11f864d013a000430c8359074a295a3abc5ad032a065c0c887570e9a0dec54d96ef047e233c326809d0ac60004b8a970e8eaf06442d6800d11e223945e7856510a24a7446a4743874a0d62397c0df047d1c661b08e768de3000c49f8065051623f2377c72f1cc91bae75982572ad116be2c08a2a869f16f42d78195032208fc1a796ee8dab00c49c093868d77230c5048583255a55aa30cc5632e1d173e0f181f1243d170674580028af70e5c745451189965362284c9730cf628220bdc7db02f50c161b0856302c908ce33d93c88407003455641878036267a0bac19703220ddc167401b801a05d400d8e8f1369006e0ba800d030e006c5564187945a0d842ac8619030e572c1999626830f0d84546820304be236c1c3838115262734288892914f505d61b081750ab2061c54689bd0a122a7c3ab9626830f061c28e89a8830f58a42ac8d21070a0e0446d89cd0a26271c53d4175801a2ab44da801bac522a02006c187001a006c42181750466064c0cb81910af60c142e0833b060e1c543fe45c18322170414489388b830d841c093130b9e097a1ccc39f298108ce421801b0d7505d6421801b0d76210c00682328037061c006817b19160cec1bb83ab2b16006a012c56709761662006c175004a1b840c3871902f6003400f81190de21acc16090050dd61ddc3774175830e05d435d874282eb00943708175030e16142d7800d003e17040cb819102321b54b5882d682eb06041b08de3075a200c3db8927004a06043708361075a200495888fb0b5e064c006801f0b82065c0c881190daa236c16b95b306764cac1cc4025804a061c42187e502e91dde2c287768fcb05ec1b0800d003e046437886b30582097c812902706fe4b62378c17b032e064416b833b2b1605ec19086f082eb210c0ba8387070a00943f28a0f0ff905d61b0819703220eb412f88030d661edca1881070d7605d416b4843830e1d0e3a18757870a0e1c1c088f1157a24a44ee474391f62a3238cc36102f60c544ee83810e320eb238dd56f0b311c6640187b70ead00960c3802502f60c8438086f1051624aa378c6f1051624c2378c3870dd6005c47d83771006222c425895282eb0ddc1448963295e254a012c5b70b82009438d81750de20b0438c86eb0ff91c6655e801710024aa4aa8857f14e11bc60ba831302ea003400f81190de21c64400880325521edc493876d0e861d5ea428a8c82eb1aec0ba8a8d157a157c3f1474383021f9238cc0170e3228c2012c1870756003400f8715064e0cac01281190de2019230ccab9137658a4543423386ee0c120c3c619030e0604119856506c2210c44a87570e860e147ea9627135d210e1b088090f7e3994a18810d117108ce0ca81911086241404e92cb0465210e3df88951d1219340ca8191254208ce1198385121508ce1b083ad1006222c1198fd512151aee35d817520091f9646d94af11d51bc60cb8191287d061e30c81870b0e16dc006801f032e06440bd94fb03021bc43bd87e52796046416b837706c20a241cc88ac8fcb061c2c394fb030218640bd891d06c2003400f81910232577c16a46f1867605ec2c394fb123a0d84006801f032e064408c95df05ad186654f83611faa186231ec31314cd18660c088f08037064c0ca801b2c6209ba2e7c6b31006260c16a4305832e064445442339096255a0c3c18702f616dc0c98015003e17040cb82330e460c54645833b060a06040a1457b870e0d842b285ce8467061c0bd82330642007c00a857b028e064c0c8863d06ee1f944ee8a9f157a24ac378812d0c311f960bd81810fc91bae1c386ea8fcb378c3758aa313c223dc096857d2e721bbe0878a928c7b061c0bd8233064215ec1b0863d0302378c377896b0e330a1449846ef875a20049548e691faa22fa375c361032e06442b2825f1e661f8a31ec18702f615ec1b089d115464acc0c088e08467061c0bd857b06c20644645837704662a7c4e88aa30aca0e042e7c25f2a221f8a119c23312d60a14032893084670e1c1b08191075a200440192a90f6e39a44ee893907f2241411991e28af7064c18a8932830f0d840c387e511660e1c38c88a71572) (q (ReplayFast.packedGroup 6 0x2a842c284bd0b32159c5478a53021e060c50283050f6a1efc9588a730b0225ec9b9874713be4dd455f492b83062814b848a29151d24a640086d6924f159c6eb492587760ee4276c83909d92476a799522922b16042c18a76921f060c505490b8ca63a22481c6530d6d23f6a4289f691ef0dc49d148d985be2362478c5fb02f923ae2928db491cb392c73096291a991bae95892a90dd5238676b93ab2575236e1b7900891ab15a43b246c3aca6352472386c31cb91d76035820908665102390c569265e1c84b0883da8e4315a499793070eba0cec1bc85e90e4252ea467c39d062e560a0c3c39b06ea15ac0c348cd8442026a44bc0472bf521be059903c90db035413846e38dc622422d7c86d10de4aa444594ac83f31294add8679112d070e129805b0385035e0fc85ae8007000c06b47e580061f9214dc0030535061e00181868327000c0c941978006065a10bc003042d216e001885a9187000c5034869800621a243cc00310f11ece001894680df000c03740b1800602c237ec0030f65003e001800e8193000c06445b7800616da372c0030df917ee00186e4869f000c1a745d5800617ea2e0c0030ba9152e001854a8a8f000c2a34539800614e229bc0030a6d137600184dc8243000c09044c38006130a011c003004515ee11a81b880bf017ca00419583de4162032c1e9209d00560f891448007000c1438014801b161498b40038006019411480148007000c0c0905f1249000e006874d032a243c00185c10af62a6c1bf839b1206060c48a8931124a15542588ed2832b0a2400a4191897a24ba00dd3750655003600d890f001a061200dc92b032a064400d80028ab719f42ad46d5811e1b5220fd591155649fc20f9086917f194c1fc48b9a41a478c0f2906491670ddc7ab48ad8746080a454c1a91df1229e44097028e5715ac3b240d9835e1e3a06bc0d901ae008c3959672910f084401e820c904b0bfc17c8358800b016404780048fcf0a64ab9471f80ee1c7a33bc5ed0ced04be09787cc8ac3158422485308ed31acc80046bd858a47ca2e1c00b000e051a2d7c03d23a50a6e0ac85372e4d08ae2ba913482eb05d4a548181073a56a410d826d2632170c3f28b8d0456301c2898c00845708ac4538bac845758a45fc822b0a262fb2115c56513724a720bac39d2b52086c13681d305361f9c3b4972706b20dcc98c85c30fca2e340ba8bcb174a58a45e241758d7a0e74ad4821b04da074c14d93190b861f945c68825070a08ac5d88c0b11520e74ad4821b04da074c14d87e5171a21943818bf3180e0c242c08175253a048c7e7422b870a0e74ad4821b04da074c14d87e70ed25c9c1ac835b2632170c5c688870aca08ac09183090e0634845d7422b870a08ac45688650b5e2fc2456c3850b5e2fba115c3850455221e1ce95a9043609b40e9829b116615941c2839d2b52086c13693190b862e346908bb2904b0e74ad4821b04da4c642e1821b171a2b1c1ce95a90fca2b6cb148ad28d7b0e74ad4821b04da4c642e187e5171a209435e8adb2bda2b1a35ec39d2b52086c13681d305361f9c3b4972706b20d6c98c85c30fca2e3444388ad0d7a2ecc459d0f71002005a456cbb111533034acf962c910f0e141ce95a9043609b40e9829b0fce1da4b93835906b64c642e187e5171a221c5d88bf30b0228ac09183090e2a29fc60048878d7a221c5d69375114f144c5d54887870a4b3c7838e89110e2e9a35ec3850d7a097a443c64d097621161218843a16e11fa412c39d2b52086c13681d305361f9c3b4972706b20dcc98c85c30fca2e345e595ed17491da61ce95a9043609b40e9829b0fce14dc0ac835906e608dc05780ab0166027498c85c30cea1f945c68825108621140c0872b10d60c240be86e10ade1da45f38c07181a158c25896f68ed32f3c854889b0ed2194c5f4484595b61ff45674843904a210c5f38bb10ac60e146904843904a0e14854865312aa2e9a412cbcb17821ff632990a88fcf0e743a8874f26321d4c10d826d25ce135214dc39d067a0a6414d853713291f961ce821b04da074c3a6837b0fca14dc0ac95fc8fcb0dec3a6839d04365c9c9a789948b870ddc2e1477786c2200440192b10f6e4a640a781648b6f0c542db4235805208d23abc55f11991c7e01490fc8e27015442246f186e6573a377c3950e3d032e1a380ca88db11b43f343518bc20d421a1c343156d1aee0148f6485d70e74175468f8afe221a2dec3a52ab916de1ce87128aa70d74ad64509871659b21aac5db29890ac601482b0869f0c54347432f8bb624d215ec029057908f618c92a481970d5406542178b164d7c50f8a06832f162c503877a8327162c1ba839b030f28349b5417b8736562a0bac5570aa62ff20b1cc11061500864a5884e802b1bc42de85b7032606540cb819102f600541b996ef047e193400081750042080c34383af072a058c06f81798f7a4464129922282c70dcc0bc8970804306540c88373047e0274b77864d0042058c854899082c70dccb77864d032a064411f809d2152058a0bac195032e1d3c1cd835882c706540c88373047e02740598a510ac6085c0b38163065e0cc40838175063a0c44495823d0fe220940c3423d93ba0704170812902fe23c2010c021137a0d9c0ca819106e608fc04e80b314a2158c0b382178f76209c0c3c1950322) (ReplayFast.packedGroup 6 0x5cfa2bcc293062644b2298c5650f6a22245458e8888cf29ac74d43b98f86226c3b695b30dc2048c3bc4149877223b40a444618c2615e21ddc09d2e1d0ee61dd83b908ce2a521ddc46112420eea230c461030a0ee40a488d711d90eee47c81488773052447681490ab2147429887bf1dae0ee41dd8393071a237447c89ab139e04f43848778877705242ac851d0ff2297a1dcc14911fa05241dd83b92b4624aa298c1490ab20eec1dc87470aea14c22bcd31707fa01c443544ed8e0a1bec26144678a3a05262308149156a2a0c418846108ce27f41b08149156a1d1c1dd83b90abe208a24ec311146d119e2308a8308c2157c0a48ab50e8e119c3da8521155205fc4738583072639e44998aaf025222d2233c46102922ad4390891c8293118454181490a1a2a621dac4c70d61052623081490b161dec1cd89fd074a0a0c4c5414988c21c544eb870115521c440a48aaf076a0ee4541855f093a13b44618579136e0de4a25853910d2257c3af856b06d6193452580a708ce45ec41545798abe0d9c14886bf022a1e5449a44ed88c22a0c4eb8aa909da26dc277c2912b9513b6230868113161924320877502922abc3a7837910d21d7c29d835928ee09f44af449d88c2162c9b589fd15061c5415189d6876f198c3b2414988c224942308a6902920e9c2c78aa9093a19d43bd958b0dc20eda24ed37702910ede24e8a98829311844738a6908c205244fe836f0aca1d141dd83b90b0213b20a4c5650eaa1d1423083bb076e0ee44968aa902f62a6427788e70afa20e442087890f6a1e443e18a69120a3c2c9b8809d13ae262ca7d870306321b7c0a486f10a7e19d44af84971d9a127c525847d277a1202277c461125a2aa40bd8a9926ee283c33a86e114d212762b2874507760edc1dc8579108213bc3c881231ffa1272277c5650e8a0eec1db83b909dd24d61da83bb022a137a496c461124b1484541491d82fe239a390c3bb07721d1c39049158b1a151c0be4903843e0874a6c48fd8a3a27ca47cc51d0a2629f2479c8c3032e25bc1d28a3891db14742928a8891af14742898a9502f629f2465d36d13f122d6b3d89d6906315fc53447cb874e1c549a2478381a20334011455d8b1e061a154c22d055111860c184610aba279c28f89f28d6f55a42478eb288c3060423086b70a5a1e0a35bc6b71061118625d84608f071f2c0c086b70aba20c43c188cb116a235a418c55d0ace284428f8a408f071d9c4768a490b061d9c35b855d11e620c447e89010f0623e247ecaa10a2a28ba418c5830aca20c245ac4a911691e0e28a8aa50f06299247cc289128923ce508851514891e0e254878291db1adc24f84bb14b222d451d48d1808a4ada45dc0610a9d22d62bf8783876e0ee43c144618d6e118446848af8ac63482418c36307720eec3a384ec905f0f741ed800723d9208e41c87b529011f2e54a855d0a3e28d2390c58310711ade35b816b08aa118235bc55d0e421adc2b1855d0f96060447988f911960e1c69088bb0fb6149c47647f98e8e0eec1dc857f12391ade35b855d0e4312bc0c088ca8d6f1adc1d383a5050622d235bc7cb0ac60ed41dc86b70f661c841bd87f91056118c0538181115d1fe61b088090f7e3b34989893a8f970ed41dc89028e4313740c08289115d1ade0c088f288c31adc3e584610b02157450c851f14bd11863fc855d076a0eec1db83b90ac623f42b4892f093e1c847df88390f12208c417828908c220c43268497260e0dec4a748fd870a15745178a8f095e23f4958882d02e602e41db83b90512259c14189932a96276453948fd8ac60d841da83b90f6a208c0b38ecd2bca118404e8967137e0a2c32692c512591fe63fc8747152a230648a938c8ff3158c1b089248f9729042ae851f14211ade2ae87cb0aca157435b86530e8a284451d83bb076e0ee42c084a90f1220bc34a84968d6f0eec1dc87f90b02286451d83b5077212bc35b47cb876a0ee446588d1095e240a2aec8c10f9615740c088f9070e24d2460c4bd0f9615740c0892f11e623f4476886511820e0449ac8fb11b924ae4018016922b2884401490f8526293247ed4af11b9231625294868f97060c2ae81811189157647e87cb0aba12f4497890e91fb15740c883850f9623ec54a47cb897a15742b485990b0a160c1c987470f96299409589330abe297a3e5c7cb0abe15742b485990b0a0e4c48a87c91142060cadd89f28f97060c2ae85690b3216142c183930e8e0eec1dc85310f9623f448acc2114f923f63a383bb0772160c29887cb10721ed41c985690b32161461088fc90630ed41dc86950d3211823c1d5bb0cf220c22aec4bd125624543c1874507760ee449a8a7d0aba39e43da88390b02299249ac74507760ee42be812b0a1a2a542b28517107224cc54487b50716219449b4783922a24ac3a283bb0772160c49a812b14fa15743c1493592561d142c183930aca24ca48ac5850b32154429a892b122a24d42c08a5f0a4229b249ac74507760ee441c85310f6a1f2c9b9893726ea24d454a9431029e56ca49ac74507760ee43c1c8390f0524562c2892b0e8a0eec1dc8935122a20e429887b50f964dcc49b87090a02048cad98e79152924de73c89ce926b1614495874502f6562c380837f0a02048c499858113de23ec52f493387760ee429889318f9605c2495c3bb1256)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd9c15642b785920ada37dc31f0df51e562b9879491ef0e5447b4ab78bb618ea55ac21b17191c7e75a871e91df07f4477463d873a18f212fc36104bd28ae1c28a2a80df0ddc0374ab387060e0464c4aad8a4a2d4a551d72d1a4a27e467e483f8a3a2d323bfd0f50efe2a8c55689db12420d8428e8cc50a3a15cc41f8e0e955f0d8489a4aad8efe2912555c525252d1dfe258877e8673348469d425b871e4c5409482910f861f149e483390fe6096a554c10d2e712a961bc85390ec12a8e3bf8a7d09462a0a550d65526e52a7e7668c4e953b194cb384a9b81ea001254cd1370ae62bea54ac21d043e114a549c12500092a46a2588c28eff1dfc87a4a8d989e1f746d64a7ba226094c90e49f5852a02bc08c49db8a3a37ea4ecc37712cd275628e8cd08eff1dfc53d89d913aa330c2b985590b26215c40489da93ab0e0c2ac8a8d0ab215cc2c9884f10a24aa43db919113aa4a6a4ecc5550efe29ec4fa89d915192a3e28e8d30951b2a342ba88fb1c512a361b08f26878715d41e1859293eb15543bf8a7b0ae627fc42888570f6e202454685550ae627fc42b880913e92a3600b948519c91dfe3bf892114f60a0c2928cd68eff1dfc4908a7b05061d7e2928cca848f283c385871126ee0e9c490815706f629cc4b9875f04ea1924a4990190572091a3bfca7b151a15542b989ff109e20b43bf8857101221443db88e3290a3272546c28314f52a2e6da8db7295e36ba544cdab1b5252bc6d14a73874e02bc05580df12291dfe2c6877f295219d45394a87843e065a53dca7b150714746d14a7b94f62a0628e8cac94fb14746d74a7bad7a24842aa851d0ce2370a53bc10f1a2129ce05c8a5c84b7096c1704a718ca63232536c38107063292325c4510c9529ae33c8e4092cf222c4b34a6986de44da533d20d03d24192532d72323f1298e01f83e292cf546c4b34a4194821a224e0c4c312e62702530c1f503d2487a52fc69d250526464c891a894bb15cca894a5989b608fa52bc6410c0a1a1a529c5e305ad29461a183731e760eca526c3730d161d3c1cd83b304ea0ca410f942094970e6c0cb4a458a4a14747054a41843e3f0a51fd373194509d63458b8304e901b6036931e947b0af411f4a3b8e2a1bba51cc5250a3a2fea51ac5db2be128ce1a6810509b528a6a038a289463162c3bf4a2f834a22f49664a2d843a026a514c9c10d11289e38784c29443077c27f4a19a64a286250ec24513e219a23f3c1370fcd2866bad88ad842222b41054a11841e3e3c9904a0d8e82282e21e8445007e526a1e4c3c920c9282610d83732a3a4be2503c5a721f528162f086349407280493c86972501280634a869d24f503f60ac80fc93fb534c12149fb834a3ec496649f7a6224ee428147bd8f7a3ba24b6c39706e64edc5d4896d25d24b9c37984d492db0e5c10d9503276e004c4b649f38a6a26d4a8584fc93e309142f3823e93df48740f490868ccb24d4332429d853a1992156c291021a0ab2010c021253927ae36789eb144527b621e803f088927aeadb937893cf162c32e86630d22230c9af49e1a7a24de24efc97312f127763098607088925be461896e93b7005c66749d9870e0e0c66d49d787020e0c64d49d5821e383a4e8c56b001d273e3728216939b162ca7d49cb9b86579468d49a19b2a579468644c786f614d4263876113424c1a456c5e10c61211610d88ac816b02d4b108844938f05649a649c5898e19921dbc37b0d9a0eda4e1c445087e177c1f149c1843e09123a1c74f04361d0a14fc5a70b5616a414f937e937f15dcb5f48d98bfe176446c49bd8d2217ca4ddcb830ef926de09f81370045243e18a890e936b14d48f8430f85260c3a332c6650cbe130a4d7c737058e1cfa15bc029056d26ae04d959508a213b24d4c5230a3a37aa478c3a311e1269e8d4815120c925fe4bf8a26934b006426494d89343198c36d499f8a4a1474726499b8a4a147471249978532080a4cac1c105c106560ca91d89327569c6a2411d8026001c08e4991829a45524c7c52516d5262e28e8e4493135ae4a7f8e50906320c41364987ad1617024c2c5c12e65260eb4593770df2283a37fd68b10f23e7437286ff2e651be637c86e492fb040ca6a49738cc6197426149718cfa2a124b6d2e9053d25ae1ea847e927f0e0c49f49658aee25924b3c7b7254d25962b98b5892c7194c32a8c6092bf30d49598aea92bb15fc89a4957870e0e046c249358ea24d3a0a4c385126900160a480048f1b05243c6478182921e0242cc14910b11e2e0a4878a8f0b05243c24953870a0e0c57f494d929a2daa4a7c581128d253667493711c59252e1b99622928f0e2c094810f2e7125162b384b70a5924fe1c08c9e828f4034961814692771fe469949398a4a38b249bc31d1e0124d61c08b2892670a4c73e492d9dae340a495c5811c55249609186e10ef2324a48ed2a9260123f605c8ba891f31f0c3e283390fe659ba476c58111b9239e1bd87b291bb19f40609371113e2a1246bd66b26e522d636282d090d3086cb1a8b8d0cea210605c8a8490630404418483f8cfe44d2418c073028d067e306874d280e2e0c0cf897905265592411c8db0d2a5bda3fcc4ab0cf25bda3cac4ab177d02ee02c80bb0e431edc44587208eeb0e3c25580c1107d1c860a4836f0aca50c40b38f0701ea00bc97846fb8d9e) (q (ReplayFast.packedGroup 6 0xdec1018d172c9608fa19cc17f0a4a374c6da86530ae6236a15cc1ab04250a8e258816305320ae419c80d529520a8c2aa83c286730e8c06a94b5027604d4a54855504364c6429b826d2a0619d496689b9095a0ce24dcc611296a04d409d89b886730354a54821b074652d409a813b0a6e540c966826d037e048c19c42b98962058c14c8aa302fe15545638c4f153e195c23380a705721eea563c16305322a8c2aa85750b2621443db8ecd0aaa05fc06a94a90aea164c42887b71862213c954952f18852a8e1d180d5296a04ec09a817f2952086c98c85372a0619d496684b12952155456388ca93730dec97481b285470a2461e82a318f5232e28e8dc2895b15d41c396f70ede127c25688a301e220240458aa2867315544dc83810aa60ce46a88573119627fa4dccd771a1615cc4dc89fe9607022c0784af990a22802563c5751c82164c4dc8cfa95230e04b874a3f863a573a4f3d6050f691c5e0e58b8d04e2088ca3987170d09241e95492b12b66241c091913293bf0e749d149bd8c7a56e24a1c0cf01a6008a454c31b0396022cb044299853243d2037c31500dd1dde1b087771cc91de61d2858b2af61a040cb877b0e161a0c3a6821b06f61ab44b988a92c791ab61bd83a504364034356853b00025c9c32680af25421d942f981b10d961b92356c3a50436279c8eb92a1015e06c44de43359dae3b346164299853205ec4ef8163066a297419a85bb8aea0e5c2dd967b127a3a6c2aa884f10a24aa43db8ed7161254bc58345bb9d36196442885bf16350cd60bd83350aee0e5c2aa85bb2cf624f44a145bb8aaa3a6c42886590f6e3b5c6a843358aee05ec1cb8555127a16ecb17821b066a3a6a2ddc577109e3a6a19ac8512da628fa14cd6c513be058c3bc829915223b3419a429982c60a642dd85250d592a8680694150c9a198c0008f511ed614dc069891e8d5b15545488ed7154204a494b86ac9543363c3828d06952315dc3db88511d3516ee0b182990aaa149494b85bb1b19128e2928d4e8533086c1b983970aaa127454893750fca02e4069829b040624d41478299036614dc0ea823f04de066433a96491a76128c94e4a918aee14946a789b91d351de62bb83970aaa2a44427885125624aa4b1787b726e656cc3b6821b1dae3b3409186e115421de474f8c329543155474f8c22952315dc74d4a698a4a30aa4efc9df02c62a440bd87550cb229a42ba8b0303e62c72548c36f0aee44da520c12907162aa251fc84f10a24ac43db93731dae30bc5bc8c1a93bf058c29289df0fba29a42bb8aee93bf15541b98b5d252e164c97188508e0b162c1cd877b0e221c2c0c9853b152225cc10f8a5084eb162c1cd877b0e221c2c0c9853b26d64dd40bd837512e609d4b9d4507aa0214cc29a831f28461b3c1ba89df127a1c141a2873913d6182428349438aee14746be8aa11a8120fe042820e8eff1edc00e475f8f6a5792295ce1d26ea35b20b1c1630efe20fc3af883f02c61dfc51f817f0a52154429589db095619f44a18b5703265b2a51fc83f02c61dfc520817b1c0a4a7442792b126e228fa520c77f02c629040bf8aac94830e3c4ed80c1155626fa41fc1630efe20fc66196ed1d3e290254cc4ab169520fe3bf8163107d29060bf8af8947f05fc5ab483f82fe276c2da883e8ebf333c0bd875e82c712c40b144c18a4a38e219ac5250a3a31da15cc82729f1058e19a816305721dfc0bf84c08f7b4c0c4ff44db8a3a149467044c1960a0dbc54c43358efe0cd40bd8163057205fc2aa84c10b2615cc2ba8b5e89831554428888b0ce22b1a19ac16305721dfc0bf83348947213c41684a2866b14945bb865316ba236a0b1c33502c615542bb859310a21dfc0bd888b0572136c2aa8e9f0f790cd60b185550aee164c42792b1057228fc2aa85770b262144445884f1482162c51887150cea136c41692b10892125c1f284fd0a0613040918839066a05c2520c16b1481136e4858cd882c715542bb8593109e4ac426d877f071e4dc44df817102462e940bd868b26e605440b186711aed058e18c81630116095c83141638e120c640b19432974b15542bb8593109e4ac49b8899a947f15dc2928a3e8f7b242c67c44db8f7a136a5bcc3950632588c19e90f68f7b1dfcb66855502f61ef45bc817f1723148c5a44b7982f61ef41c88ee90cfe05fc2918b3c960f569c58847bd871e26fc06087bd0a463782581cb7b2c562c723dec57507222e442c989bf0dc2213c05c92b10f7a56cc99296e8958f242c5bd4abf80e6050255cc6111ff1293604280f09443194c32b8af089b7148c65d41b38a6e25cc1228243043e136c0d984c28bcf288427e42b989620ae43bf8a4d0bce2ae4b3d85550aea164c42792b10ce2147457e931519392ae62aa8abb15722af628e8ce4957714747144ab98ae6164c42792b126e2297628e8b66949b0ae43bf817f148314942aa8b5d0b26213c9548a41149a2c0cab48cf6949b15543388b7911da38ea520ca410576335c74f8cf6948319c433e8e3a940315cc4ff42bb95f619e458342b985721dfa13ac275149a29040d294928573162c1cd877b0e16064c29d936b0c1a05ec1ba874d04ea501c2d486492e761b6c1ac82b905760ad424145e782fe1dfa2b0c7450ac115ee2f3857a8eef15643bb49ff8aaa27fa251c4a314b90b2634f8a00855b) (ReplayFast.packedGroup 6 0x1d1c00b9135100619e431080a481eb247448340a58b060d842b18387002e5c3c51587e31002029407a92b1000a05ca0b4c7bf02d117ce31581a9042514ee1bd821b04824b5c1d2874f201a06c42f986830d021a4429d800e90b71294a9845038a0626d442d930692e303044b846ff874a1bfc299957b0ef61a044c34b1f9c6623b46774a7584360e941bd87e501be034c44692d713e224d44b986e503aa29d258ecaed048e2d6a0c7cc6b1c56063c6b94b09961209f41238cd4961331ac4768c16960f091c71948b5836222d4a77452f8a5e05c257fc28b05062e7257ccc3715bb09f46504ac78a1636f20c7d6b31d9906360c6818f0fed2b0e33c8a54955b498420d928c918b112433c88c4955719ec52a4aa38cf611242528aa28f670de43d94aa38182521a54fd6410dad15562aa8f0a8d8b069496689fb0d8a22f254ec5d51ccd091e2b18657014e3b34a6e8464833f0e9c9bb8a0f02ae512c3488247033d2a662b196f0950751dcae3476586f6198c2ee876486930a6c003821b06920a6c75a952494a7158c3f1499784360e744cb4a458c1e4c941384a01888e182421f49ff800e036a4edc6a1251926c691690c308b648da4c9c5e105ad262e4fe834d14a5260e380850e8f7b252c3de493f91f6381a49cc11b125a44aa499c12d02562c8a496c10d021e34a2492ca5b03090a660958299279123ae33c8dfc8def1bdc00e48838aea1ed43db87bf2552214444a95692bde164a434c221004520a618a8932828f144c0b181470a3a381a403c0412e311ef61ba94fb23ea1b7c29986cd281e55c2338c12d02562c7a2aac7c9114254b2233c28905162b0a1abc313283507ce1448adc828f051c0f9835702c61554233936f0a260d843388ecd0f6e200c4289313140235c2338cc690ce215cc9b689fe88cf1ddc28984668aab051c0b185130aaa3b343db8851127115562928c7e88cf119c5ac89650f79051e0b1835703e6051c28985548be30e9c418886a8aab155440382830be20e9c9b78983110624fc6908c92900f201c14185f1105214946744829874e055c3a7898a8be325942f88e9b109e215c4168809051625941b0877726262d6456a88691651201e403838307020e144c7852519d2360406a87e4900f0d841d6852510061edc4c9414783e60d5c0b18513028d1ab61c1972c828f1d3c2aa882902ae0e9c475821b01aa21ac1368073028e1ab44288a011c5e201c9728a9c8d5b15543db888b153a1ab2475c9250ae623ac4ff49258506334a475c85111160a0c522482992ca20a41b1913690531ddc5b645f18eee2bfa0f9c92502c607cc2898c4713b63b320f9c92d03e5119e7668aea866b0ffca4741f382c607cc0bf85f083e716440c2892502c6144c0f9896511d60cd44ff88510f6e59ec414433588ce31a20f9c55503e615dc74d88510f6e222c48583349273280449c499587122652492c925125a2a0a441c3770e9e1b3c4bc968b0cba220a4c5c21b01aa26c4435492d8a260d5c1cd81630b2224f44c4492582c617c4492851302c605fc4b288eb8aaa3a6c427885125621edc496937311d507ce58a81f3131524964928a8382c65b7a492ca5b124929164858cea8be3144c2aa85f113b71edc57c8db0924b0d5c0b189250b1e05fca7d96b4924b144c492896513fe24e44a58db0924b155442887b70be20dccb1188298a4a264a403ced71a651ab676b8d468be33b5c689435786ae058c2f842d3869a0cfc169467191c630d21abc35702c6144c2ba8017100e20a44ff851d1c4118fe2928d448a5725e436794ca8963075431f435782c612c41ab852a8b77043c6e1435782c605fc289970d16de3a6c42788512562222c9b9890b1b0a396cb3d83568963058c2c885bb030a144c2ba855509623a6c338846710a232bc623888b0746035448593191b9219d43f28e411ab116ee289817f0aea1554356851d0a4a12c474d867108ce213c42892b11116337448585bb172a4dcc61a46ad82fe15d42aa89251d36214435687b7093a23aa356c84f10a2436c3db8b790d5924962ba855509623a6c338884f10a22bfc95887b726c256cc76b89249363543c0a345bb8b762daa4c5c90b16d923ae76b8b1491b7020c07846ad9d9a5c6a2f8c513131514ae2898dca86af14942898e5880df0d3c1ab806e895b0e1c1c28b56878719e49e4433987020e1459142a3870a3d8214cc6791b41058e0b1833901aa52a415183c3053214acac684ac8a570a8c2ac82990a3a1fe46fd42a385320a8c54144ad9ade0e0447d8e0e867343d4151c17f053212b40bd82a316ae05ec2ac8339253a381219cc577109e214495887b726e6569c6b78d2f2cf60c641b882931cfa387a151c4ad0ab2058c14c852b15322d2c94e867910a239043db8b23067259ec151452b8ab20a6474f89da895b2aac2568299155a0a642bb85590b26213c95893730a4a14aa256c299155a149470085591d3d0f0e14c8a4486733b5c58742a390a2213c18895f70be22d5214cc4b105460a6449083390532058c1e1828901aa52a42928c6d187215cc48689fe87870a64151816301aa21ac09d817f29520e8c10d8a732a96540c34092cd064e065c91b8a35035203bc1094339853205fc1e18339136223aa1e1c29912420a8a19cc2a30532058c2aa83390a4a05fc3a783a302ae312c10d8a730d5a))) (q (ReplayFast.packedGroup 6 0x52041418cde8da733cc71b88ed1c35115e22b86f70da60a0c66446d38506325445783330da51d8e4578c948eaf23b469a47179c5615f467388dd1c211bde1418cee8da7572c66f46c79a5a2a8c69a46bf954e4dca348c5171fd91986091812d296a3952295c33d152d0ed66c584ef1c95064e0a291a882c30c4414996e30c6650e430386ee818f031c0b0819302fe31220c9c16102fe064a1b2ccd503822fba157cd870a4235e20c9c0c7032637441b582af1ab636cc6de9481293254ba157c16106ca035406382af06f21d3478a94a904461a446d3856b261219841da8b028327031c1b281930192115e0c78dcc855f05840bf8161018e3454157836501aa0e8c3488da70192374422b8d5b052236cc33c93b31b8a52d409d8135016236f42af851f11d236644e78bc888af031c0b082af06ca1a446d380c9137a0a1c5e442af818e37340b082af064e0d9406a94a9158d0d96063827d19610abe0638d15021a046c8aa418f8a4236f208ac6bf022a579497a82ae82c3031c0c7816118922bb4643837506ca1b1c18f8c750a5630dc98a87c30f921edc45087572b9e031c624852b186e04a44bc95010ad616946318c75021e1b3c18f8c870b060e4c3a38375182e4f0c33d828117120f043b886fb068a1b84a4a89eb08ae46c426991ca8a570c7c1ca82930a551b1e641852118e90d966148c872a0a55a44e8889a82c3063c0b08b7506ca2cac5ad86f72a5d0d960b0818f16ea0d9436386d30c7a1b845ad92dd0def2d843bf889a8d8f06141b2839702c21b1c1e086d3850e2b5a363c16116e2063c5ba8b5b0cf22c5c36383332b962d82363cb7516b615fc58b876f11361edcaf28b6086cb058413e8b0082c306140b08365072e24f40c786c72cd21b4c37b8d87262a1f2445095231c651bde4a48d732a92226c3db801d1af11b4e0c78e5f0b7b1484725436582c2063c36383652a0215ac2de8af9262a1f0c3db876286cb1b1c3698add05534c543e488a1129255ac67741618d8e06141ba818f05520e5c3de816107821c5c2b587610d660d946828d3d0dee4c521b2c287177a59e45fc41618f7a598c1b28a1f1b0e4c54aee810d0f861edc0b04a1facd225246b9952311361edcaf28d788f7b0dd46c58d4d05221ef42b58e4b2d0a1d824e9d37311ae1f0c3948b228f7b386c4e987bd06462e923dece1b1a9a362c09496690f79274e1cb89d28f7b3b342b18e5f0f7223843f5872905590aa63638185031e1b4c3de8a1f06460aa250fc27d13bb328464a850919dd1b1e0c28a5b0d8d14ae1ba83c10a551d8e00e8ecd1c111b4e0c785bc8d8f06140c786c70da6581c3b1828717591d8eb3d86d32c0e0dd438b856b0ec61d8432d811b021a566c143868517de19e48bb4717850e2f8c1238bee8da73534b3d8e5f0a2e39547258aa7021a007435f95cb0f6a1ee419992b10fd605cc15780b918120c5c38b46c7831e06142de83750da615ac3b0960f29b629bc345961f0d8e066c90147bd823629bc086868b2c3e45422dec27d19e505861168160831f031c0c78c49073631d42868c7d2b161484641418f943e063c594858b030e2c720c7ca1f0736063c2c5958b030e2c1c2de82470a42388a369cb090da516f62908e08831f063c3de8a1f06f22d5c2b587632a02554c32d86610d962a945ac86e5077a16f413880e301ce26244ee898496b32ddc37b8b5896af287c1cd818f16ae24f4583cb071c2d2d5e39285171311287e0c780c704fa32c450f8da70192085c581cdcd158f2b1c6e24a1f818e1a423dec925031d064e0638b94831f031c0c7856b0f7a31245768c29030e554c2b786b3032630dc5ab9372832715ac0c98c7d06ea583c5c482811606305a3dec18f0ad6031c3de8a1f1a2a064c5378d430192145c6a44a1f8ad606140c98b290ad6554c35981930736287c06489070a2e361c5ab8b78920f241c6bf8b578f862c8e3f482ac943f2d5c15483c10a2e2c8a3dec18f030a15ac1ba960f03260aa40648287180a145c5ff42a9850e1b1a0c7c0c7031e31246318aed18524cb42b18ed70f6a4ac49b98c3726ea1ef450f8c7c831f031c5d78bab172a0e6c58e810d06d6063c6ff8d6b0b020a449b987c30f6e1fa41548160831f158c123818f1ae6162c1c581292b0e238258ecb1d16a12ebe69682471a692eae0638b9526ea0dd43de960f174a2e9e7088e170a1638225d2c247050e2fba5cac6911b4d2c0e0648a1f8a2e320a4e8c7b72bca31d24e7c4b9160526f606a81cb171a5a64436822325d9261628a85171be524ae28b8d42876b0c541da46d384fa33221dac6cf0526152c4de4217842e196c33089cf11861b2c1da42178ad65bfc78d89d10da61a0c10b457d8afa24aa363c27d173903261d29613130a032419e86c70dca287c26146c78d8e4d924c2c5b10d0626125bccd871e1639425bbcb571e162b725acc27d19bd2d5e13e8ce696532da42868b60964709f46774a6f84fa3252063c0c705122c8c537892118fa143463a491d9842241a063c0c7051230dc1c0891c9647321c1c3891c93bf2c044ef8b16818f031c1448c8315da2c8c60b80d52952145c63e4b238706247647d8c74818f0eac06349079afe3f7c715483b868a0a5e1a68297123d137e0cd8bbc88af158c41d878908ae57ac26f4691848e36ca310c8ed1b6502962c18361070e) (q (ReplayFast.packedGroup 6 0xe7e94e8e2887334aa434943658512308a172c56b2a01093e09488f902da094c127955e855f55d4977410183960e7418d87030e1a5a64ac495852cba1b9406780d3020218ac443802285530e3ca8f425b82e205cc12cc0bd00b21c82101d081081e41da0ecc00913fd07460438083004506ce3619240831f45440a99062818f031c480818e833f26142fe8e50831f031c1bd874d0366080c0ab818f0436146406a83a3108a3dac426826d201a02bc29b8611039a01cc4b988f1150614ccb7f418f840605fc0c74105820a1e0c0be418f8382031c0d981a5031e1b3c1908fb10551063e0d980c70406067c0e8825904b6529c15781d91b4e36f42b1810f031d076647188fb10025294725418f83b2063a0e8c1a502ae0dec3a68293073e3c5418990191daa14e40e8839928e650f410642af9b9a23ec723425b9962337c7b688fa84b3356c7b6825a840706cc063837b0e9a0614101821b146e0e5c5504203818e061412c81b305ca0abc4bc86fb0a0e0c7c49e81af292a08ec0a28fab068a288c08c801303ae4674851918d0406116c8cf80e701de439c81f825328090abe0d98259030a0ed406382e5055e0d945808b7516e22b5c5b08b5b294e1b9c2bf867f0ee2226c44e87b70fe65204198951486cb2a9c09493730f861f143db87f306ca33bc6028e472d5a26521b2caa726e61f2445087c50fe604a4b3485bd0dce0b9c3b883650cfe148466f43b5818e1c1434842e586f6069418e83b32e7e51d41a386cb259a25cc074942b2a7d0aa6966832111be27d476a428f8516302213ac347150d096e47d8d7884b324940d9420399920a045f141c195fe07020ecc8fb0fc6392a0e0ccb105022f220d9c0c708ae07041cb817f03661bfcb3d83c103b234b46828b171a6a353412d8bac83b3070422b80c702fe06cc1cb83c12cf61bfc10d837b04060964148836704ea2d8456b82e503b20664397896c84eb0a44b3f96050ebe2fe212dcaa7262a076433c87c712da1e444204259965635e45de95e503b21ed44b692b11581080e6c58b751c960a444f395e48367031c0e081b3040634146a48b17129235343bc892a8407080c0d9845703820e5c063821b04ea0964148825b1c2e2dc42b196052bc1096e1c6850916a22d6c2b1876e84b335ac59585632c5e5782101c1b30382031c3bc86210406385c6c383b51ca1080e2be82030dd2235c39489068407145c6bf41b388ae07041cb80c70436092c1bd874d0fca29d4069829b132e24d40d981d50406277c9c28d4c8407031c22b81c114ea0e5c10d87e501a60a6c101828f06f6265c29b823f0332096c49a81b303aa4e1412c8b5084b7386c12cc5632c910706063845704b205fc08d86612cf60aa408681c10d1613a412d8b010a36337a12dc36704b619ec8a8828106462b5a12dc74704b513a66798e1b16ea23b471b41c1821a59ec0bd86ed073605147d593a71dfe44741b382a9052207046648b0119ce0ed62b1825187165cd20e0cfab04a2070447c891d15ad0aa665086f7165509d61da8e5e84b31b1c22b827504b234146a6817f05522c5a12cc6c708ae09640bf852f09d2385c58f8b708a5f277458044e989d20d9c19b85090f6a5aa45a844e99ad61d5c59542598d8e09d422b8cf31c36362ca53856302fe0a441b38b751dae04a43da92b10a5e096213ac0c708ae05fc13a84e88d8f115c0bf87170da632546a68b1729221b1a3abc5632c3a55aa369c7170da6386c6648b510b6a37fa369c7170ac63b5c3da92a90da62c045ba949126091b4e38b85630eae1c5c36947579dae1ed495493c52ad11c5e22b817f26ea13a2330cd2d0eae3252274cba709d218865b8851716d113a658f85170e2d115e06384570436188468a8da70ac613a437f8dd10cc21f946ad82910efe14641d1867504da4ecc4dc8dc48eff2ce4b2a93148cc302e406a8b392caa3aca274cdcd1a2a031c10d84e91ab619846e881852c02146406a83a31b8a26e413646618522031c10d837b074a3b5cb2485170f6a06646e29605047e29cc59c462188ae031c31086ff09d258643cb80c708ae188437f84e90efe586410d81850a3203541d1826d037e26e41d1835d075a154c400812d0cc24aa4a978e2a8eff58643bf462188ae13a419386212c321dfc0c280c70436146406a83a325d24b841369243137256fa3bfcd05115e35aa310c45709d218841c0877f0f2f23ec69e477f88ae0e94063821b030a0354435826d02461d8e0df85528c43031c10d837b1a0a35ac2b188af06663e14b24815701aa21140cc85f114e608fa274c0c70f2e1f9222bc76309d2356c6d38457196218846e88d150e8e158c086836702ca1ee43df87eb055a36f46d9857f099e25ea310c0c70efe188459c47578eae2c5a3b1c4e91eda1d8a3bfc37b0e9a0e9c2c78a0f130e197410f969501be091237bcd6b11da35ca348c6911311188e045821089d3188c37b877f196234546d38b390ac6043433d83910e8e5cac3da92a9105a36cc2bf8449094a2a1424b8771107202e427494a91b891dfe31183870ec70a0c3b1476fac3a548a3b1c76319911bde31186f71b4e32c41c98aa31b651bde2c1961f050644d41ae8c948c47115c31186f71ba24dbc59c46f78dee4dbc4e68b288def0a0c679462388ae1bdc6e889cd0c451bde36989cd0e2e5c243e187b706c2) (ReplayFast.packedGroup 6 0x14e41cb80f52d1e085c3408a4b2d9a28e44cd84b907a6073cb48969b08fe03a425582b8839f12e421e8447110203a443e81ce857347e40f7908681eb0a841da853902725b144cf80f51336213c2ac929c856b034c44640ad8442033c22780ad01350a5e0698296841b15c44b241cf8b9e39ca09cc139028d06e68e184e524d506ae998944e82c714d4a9c41398272283c15083b501aa21ac1d181631f2a4ddc372936f1242170c9bc8fb50b962dfc36884610be2545c19f82d703725c7a09cc2a1076a058c0d58293039e59940bb8138839f058c0d5817f121e0ae42c8828b10cd06e625c8eaf088203a443e41ab839e058c0d5820d05420ed418f832103720ad406a82c1022215642c880f1013a219c28989572e1d0b0606a83a310da09b430282230d090ae62c888b6856b035425c94e30a3209c41a6833f0c164d6ca0993ef05ad06e606a83a3296a545c9ac822312a221b20d5c20d05420ed40b181cf0b960c8439b81ab0b56285406a851904e20d3419f940b000e4fbc0dc41ab8e6e0354190831f074652d43ab9517069a0cfc15a81ab0efd0ad601e96ba84ef2984a0e420d85420ed40b181cf063e172c19082e50746055c35982c1058e0b1415a86f32ac208342c888672dba144c4ab825e841b03541d194b5027604d43ab80b10d9e01341ea877e839f0a841da85cb04ee073c10681630c5e5c7a106c1630c56189c31782a1076a03542ac85390746508ca5a813b026a1d5c06580b1149a146424f86752e4a5bdc4d441cf84ee0a841da80d502c60e8c15c87570e820b9436483ef041a073c391873e841b084410680ef01d2022cb75475781aa0e8ca5a813b026a245405886ca8573021415c46e984e209b430280ca8a0f2644832427785420ed42e5816305420ed41d180d50a0e1ba4a5a87570f0609dc1a6833f0f211d5e0b185070e811ba63a086e90b864de43cb46e981aa0e8c09d813501621b2c48a9503069a0cfcadb450785420ed406a817f0746164437494b50a0e219a374c7570ef20a841da83a301aa1d5c2c886e90b8622dc9bc91830ede22f49d046e985420ed40b180d505ca0e8c09d813501621b2c48a86e901aa0e8c1f786cf14cd1de603993528eaf058c36486d105420ed406a83a30b221d5ca5a88b70e7e1c8c30a847b299241423abc1630eae4c8c39f475785420ed406a83a30f7a1de43ab47bd854250941da477982c61b4415083b501aa0e8c39f84ed044609b213bc2770ef2504c00393ef0f2f460c16a4791adc63e9a3c1ca150e751ba628e86e917d51dfeb92828b2e391de631294e30c1609da0dcc1b905ad1dc66d786791b8506ae1d194b5027604d427d877107aa110a09cc1390355058e0b184e12d711dc6434950284e7088c139476fa0a2460c45c41ab8626099209cc1cb171a04e41898133044206ac011475f811e3bd22f8c34d052617c20d5c1ab2b6a22f23abc5c32a9a1c161a6883082c705fc0b146518ca24872374cbfd0f2a2e1229cc371147d058e29c81632d6d172e06a83a302ae086c1bb83bf01663dac42643ef8b9655820b1c2a1076a03541d18163296a52a409d813501621b2c48a86fb0e0a293419586e911025b3451c83ef07aa074482890e308fd1c5e9ea81c88dd31ba4b66470589725b3237dc21b06ee5732374c3d503a211fca9584408cb7074421f4539ad6e0de415083b501aa0e8c0b194b50ad604ec09a930901621d8432d85390d962454b6684b9010e0f5450046cb84423d522d5c5ab0b4e1c8a349c69316c90ed628983b48d27112c57446618c5e084a1dac3b9027a1b2c33086fb076a1ba41b8855900421c5cb5b831f1c621a4c382889a8e2f2424b5b470592ce38ba37dc13d07721b2c33086e90ab209f40108c688dd3051c3748b6d04fa2bac1b8898f063e259c44d869312122dba374c2e5131d1986365866107721bec37487750e0a14741b8899b063e38a44b3889b2ad51c163ba8557071e15dc28e87051c5205c41b7814f0e1b220c0b247058f9222843e187b72ad638a400e8c708dd31c1428e86e88e0b058c172899b0b6a267a37dc17b071e156437d80c113351bee4df84ab13351bde33e867b16bd198636583b9027a1bdc0bd816305ca1bec18f8a5d0d26226c445844b06e2259c33046fb8a3a2d9237bc13d2d89179e98885e68dd3389c2da8e4e8cc3147457445bd91364642297c65506da2aaa26dc28304fa2b8a1dcc661027a136c36589090da6147418f814705ca14bc1b88ce50b7a259c3e183b9014232722dec14705ca14742de452f99f2156429746d38a3a2bf2365c13d21e914be74f8cd8827b05fc297813d150114be0bf852f027a19fe28e8d108a5f19fc09e86cb0a5e051a365c6cb02fe2484289827d188d1b3e07795ae8d8f19f46dc467f8d8e04f42ac817f11960e4433f84ab1dd11b2e0bf96bc8d8f04f40bf8a7c827b0a0c09e86618a3a3242310c5131a8d184628e8d40827b149409e45fd821e338a2dec5fd19a104f6141813d0b7917f66718795182516f6289851d19b904f614185bd027a15644908cd71946243494e45bd8b7a15644878cf70ff2335a2decca713aa0d841d685592b8114be0598377141e4ddc28dc60d1451142694e8e208a0f147428984e9851231ca22bc4b901a21e0c058896a827b0e9ca548a310f961c5409e830f06261eb21dac901028d)))) (q (q (ReplayFast.packedGroup 6 0x569c28e87b70266200c45582891879071e0a380a10e86156428995a70a3a1edc42881330eee0d941c88a1b038d0e460508021172222a423343658042267a002d2a925621d1c1c98eb32b6655a43b6818d0009061e05992f8827b286c0c241338042370a050c365014204f40998187070758b42df8802830f061c5404133830e04ca0c4c6791955061e050817f030e028409e851d0722156469081891b5d0d960bf80a0838f008494e8e30830f02840bf8021014204f4ad387b710061ab446540a18142061c36941898b8e569a0c3c18701420ed433095a707321ed20c3c0a1004229720bac5191dad02860ba80a1077215dc2ac95a70a3227520bac0a10267008455e40a1814214742da83b51a62569c37587b481430ed405080c90ee64dc2064c0210c21028655d802181ea03240c480a1004215640999355070605d41b2929d0f2a215c0e38c1a82eb061c0c480c9014204cc1c1817501aa52a42b6438381420a2461641758eee1572099c147030e02b405080c90ab206241d280b304360e0c06a886b089605d424f84ab096603c468f89cf03a204cca8b417581420e940a380d510d6086c136807302ea540c22785710ae633fc6998757034e1c62227c0d510d6086c1d2826d01420d8c0ba851d0b26215c40493131a0105d606a82f3051605d2225c5591a724a741b0885710120a2c9898bb1156a34221c1c0a103121ddc33040c9830e06240a380c90e8602841448a6883130284010867e830f02841dc828301420ee409e8021028e0ed458581871a32155c227418792021e0a050c0a108960e0c2ac8d2106665924ad387bf112a3a24117810d0f721facb3b86b90bae06243db880311561ddc4288513030e1c943b3828b253a1a5434e864f0a46128c06a886b02464ec40158471270e1f343e9887b10b24f742cf91fb0c05128e592810115a10e0ead3851d0142156469083830f6e214494e8cd08897569c3db8803014222ac4288559028e061c145929d089603245f981011ae9112e2ac80a11a421ddc0c3838313ae4dbc57d44378ab24a746d740a1ab4e1edc42885130ab202840c38021253a24846d841878a4a15642258147030e0a8425184372b4e1edc1448851253a31b2251c44b0eee5b12225c0212d7910de1bd80b30cce4b4c96b94932b361a2443b86a90db617ac12142d7870a0b5a106c3850ba9061e0c385570a3a0834225843726ea33b46bd444b8a3a00846df420dabda061e0c385250ab2144c6908e5707024dd46c64187804214946e940a1a1ea0086010814702fe061c1b980b302722404106847d0896156425192e30f86214494e8b11014233fa23ec0b3041a086c1b982450cbe08fc4f8813907361bb42e0877b141242dc299853f000e11f407395028897061c01081470166086c1b982450c9a24042ac83672b4e26043cb420d8736142434184b0830f00840a3820d0192061c2c5844b01ea18fa225c20d028e061c2c58021019210de2ac85132b4e14943db84371c590836106817b089613042b6c51301ea309c3ca8d328983112c07a851d1a7d112e106817b0f2e155c28995a70f6e1efc4288895253a112c634420d841a130429280f518561e5469b44c1841a03d4251420d841a1e5c28e84ab2bda3892106c17f041a155c2928b5d0ad9083610684e1098108360bf820d0ab215b22aec5ab15bd142610d837325f25c9c3324021804214241dc8147076a061c480858b0a2609f461345098aba05ec2ac85132b4e1edc428851d0a11157601081470a26569c2ae81870f6a162c9588525129900861da85cb027a0ee4010817b0c42144c58a87751a650086010852516321dd469b40218ab22c6c0108d388b9705fc2e587972b4e1efc44a8e890c9a1edc42885570a260ed40a3884b253a05ec1068c690b261bb40599747093e210a2e5c7972b4e1efc44a87b710a257b42ab83b5253a172a3cbc51309831564ad387b710a213040bd929d1c5d1306ad387b710a2156494e84c08c7f144c31f430b8c160c2a062c0e301891e46599824715c51e0e13e8c1c8eff0cf4b8942a992e2227c1544779821a29da3b7c66723a91d0e059866706f64b5a363c3f70d4f18e44bf46618a3a2c4a2f9c5f30cc24bdc0d383e289d70a2c5ee44c58cf61b1a0cbd6890d02065a248c28b17b100160028491017e02f441c878d09d61a9c26247418c361a8a29dc74f074a1bec806853b12861934331883b00024b02391c39d2b0105861b881608b870c6c2e142ab86ba0aaa348d6b90d211c36b66933a8df702bc37d457d8aee15f237bc3b919290ed615083b48de7156441146cf8a6627ca364c15913491ade86891f885771bdc15d45f1abee22222eac3831609173e32a8e1e8b9734dc7608e248b870e9438191808b572c443ca8b1a8a331ed43db970725624aa435b449d91da310a230c28915e5113e1dc80211a1d07ce26d81f2823f047c0ac945687df08bc91a434da83e2222172c5d527e10b5e1c08b2c8583258c640429794e2319a09cc74f074a40341bb80b302725c9c3a1413986ee086c05980ad0df609144f88297004503d60a3859105420ed409c80f5030a0ddc10d8397146e02ccb938a3c81eb04e42c8818505420ed432c80f4842f155c1b7870c81eb051c15083b50272164407a849d030903d62c8813901ea06120e7c4b911b503d6b5c82a1076a) (q (ReplayFast.packedGroup 6 0x84a48485980423e1242bc0211ed92146010895a909f008460b484580422c02421c02119e112d601084b49083008472e483f8042386241dc0211bfd20e60108e169063008471f482d80423282415c0211a09208e0108d6a8ff300846b147eb8042356a3e5c0211b0d1f1e0108d888f7b00846c547b9804237923cbc0211c111e560108b608f1300846bc4783804236f23bbc02119bd1dd60108e468ee700847244753804231f23a8c0211bd91c660108dc48e23008472846fd8042394a37cc0211ca91bce0108b428dd700845a846d380422caa35cc021162d1ab60108b388d5300845b846938042373a344c0211b4d19fe0108d988ccf00846e64665804226ca330c0211851197e0108d2c8c9f008469e463f8042350a311c0211a2918860108d488c2300846a54603804235322fec021186d17ae0108c848bab008457645cb804231aa2e3c02118c5170e0108c488b83008463a45bf8042320a2d5c0211245167e0108bfe8b2700845d6459180422e722bbc021171115d60108ad68ae700845de457180422f222b6c021180d15ae0108c088abb00845fc455980422f8a2abc02117a914960108c048a47008471a451d8042388a28cc0211ae5144e0108db289bf00845f744d180423322267c02119cd13360108cd48983008465844b3804233ba258c02116b512ae0108d3489470084719449b80422dca233c0211be9113e0108dd0889700845ba44378042386a1dac0211cc10b760108e5e8553008467942798042321a0d5c0211bed06a60108a2482bb00846ec4131804237ca064c0211a4502262c1838502524acc9b983312aad000e55a80e70006022c06481cb2c6a0b74001808904364b3455a839d055208144a196f90356046c3f34089834e022415440c98006072c06481a70112082a064c39d03960b74b1a8169067a0c1c9e0800311522ad40648a350dfa033c4db90f08193072c311400385ba58d40b48373067a086c9668ab5073a52e41da843702ba186c3028a35073e18c41ef82430b860c6c00196650192081c9dd8131089624b4464413184364b340d482790a2a04c213cce211c8a36ec721865303f106a628f813082bb0b74b1a8169156a072c0ae823904f1057616e8243267206a4b1a816906e6086c9668ab501aa05740c2844f0d022a72227cab52c6a52e44bf8130889737746c88d1d12d2376a21bd63505ba069c12181cb28ce176c41f42a98552090a1dac0e715690d3e8ac9165080a457a0aec0e3156904c6098963702b90b7606f8ab48553519c2ed820e82d3086cb2c92d680df3704037851f1b3905962c082a881ff1c44951406f80de00846e783b5097a159c524406f80423704087855f1b9e12f46d5806f1b6e12942248f111e1e14846e98181048e2cec626858111da32cc10d80ff024605946ae93d126e61f0c3c484cf099a45a4a4d915882cb00846e78865069e375468c96552b6503fe0108dcf03022cec1da84bd224a04a40a88d5d206e1c243f380e301d2565404d81d080df36dc0108dcf1b5605a40c08b3b023637042af83b50b0a12f40b2858111da32cc37d937901fe01bc2808d5d0dc21c041c593731baa1f2433c94c682d310dc6e041659b56129462696f502ca19bc0538fe108ca0b7441584d102d10ed61da8dc8886f14846e943c18f92160ca6343b58a1a37021cfc5db28cd0c163a88753098506460c0819110ca18bc314825f128a060c1da830517422b145cc839f129e2e3a182c30505162bd2182c3c11966329466c8ccd0bfa29b409485812e6e0c121e0c28b0773325c655894f19590ed614089450c5e21940c88183073e0ed41418aca876b16044768bb717ce251c5ef439f8c5e2f0c5f9862904be21944a2862f073e2acc47d8bde873f18a412f88650c5e194c1418b8f07020fe212fc25f05490e662b48878854b0e94a5d425f8df255f210cc5e10935044e4d6822f046242aa054c5e1040e18d2048c56506c61d149c6970f04be0fe440088030c9e194c3db943102260a943fb809101521e8c141821884b309640b8439180422da45ba936316010e0e01094bd190d0d96010930516e908ae3028722842f4f5cad941c78fba09ec67a41b38506304a0c4c0211c6a59d469a4175804219cc0d94165989a195c6d541478caa194c62f4133804204ca09ec6550ca63102099c4df186d03d60108e3681931c248c040a18cf60622010c0f502ca05fc064857500420dbc0b280a10a26051c50d813d0ab204cc6878cfb095629aa0a3c5590266051a010c16502fe00840b285590266028428e8175143634c425586790ff2390467d4175804215640998513028f24ec6894021814205940a38133004235443a18c2f051205fc68d41658266198406485591d3e04cc54740c98266032209ec6f30d3208aa099c13d0ab258a4ad387b710a205944b487bf112a3a24326810d028e04cc050843702fe061c10b869282cb00841cf413d8ab204ccad387b7100614740108e4f0aea58b47138dc10a3205fc5b24133814204cc1cb8375028e1d0c2b5813d078259ec1d987612d02046c39a86b30a3a569c08687b9227a45c43f581f1055a2ee209ec1330ab200844cf857502fe5b140ba899a826704cc1c1813d02660d9c2ac877902ca1ed4954851d1aae54bc6d7413d826615644d180a10b2204f44334133814200840a38743038e) (ReplayFast.packedGroup 6 0x15b2237c86b074e1d3c0ab821b2582545c9668a730e090f9e0bf8051818e133c028889d0d16032c2de81c10b9e12a494283e70c9a11bc2498e89112221c43a08aac89271a4c209c28310850f9e94797470d3a4a34102923e80a3031c02884cf04960e8c06a83e70cea4b9c9748553043609b448f9325082612fc27f926b2226178c3498523076a0d8424991348bc712fc27f92830bc6194c34444138452133c0b5845501665d1c06b935b0826445493890d7211a017432445e3897e13fc94186530cbe25a421b455380a2031c3958553051216be3af82788aa7188cb5085c28a6319543e843e7818e014426783bf10da154c992886d077e031c31e92750b5e286c0e58531029a0f9c14587188b5f1cac2f1875f051219542d786a10ead1d7e33089690b851d5e9428e89251e2244237887124c21014351405180a219d444e83bf02fe18f2395c6930e170a242f5463d8a6219e42f1c2790512113a298c5130512172a028c17f00a21352065c0cb0a61173e2898283099916f625f84ff250914c642782830b851356063868b03821354189923e89ab032c0e085e3034a13541418857099a0aa44218d612a451356349844f0a2613045e785bc819709f414484c080a3031c06a8051077e09c42f18289050e1a4c2278513029a14c40e592a92a5e1faa028c0c7099e0e8c06a92e725d2173c2f192ef00a2098c06586e9148a183426a80ef04ee053420982890c7a16ba26ac2890d26144c32a84a92505014626783a301aa4b9c97485cf0bc6014497392e901aa0e8c13684d50c8e03a404d80d7018e4bbc267870b050e0532385c0ef01d203541d18085122a031486884a90512144a028c0d5074609b497380c7099e4ba42e792ef00a2186ca718b8d0bc60a242d7c693089e144c3f5836f0caa12a41c685af0d45178e13c85c30b960d844ae4051a64a035412584cf02d6178c07884bf08aa104c846928b21ae445402882310c93009cade808f215e1e8a209c69d24e61a74209908e8bc75bcc4bf45cf84360ddc48f884d04da090407680e901664ce49ad841e8af30c8439f4571850209f42bb455390f219bc25f928309ff12a4257883a899f06041ecc157018e119c2678cbd074603541ec8c57043609b40df817f0cfe13fc0d5886b0246154c3fc8ab50516155a2a9c8e30aa6200c82a80c889ff086c03080c708ce13fc3fc88e312d2200c5e780c9057a276227fc0c708ce4b0c4b480c887b30a241ec434d869a212a267c17f050619fa1ecc17f0cfd0b460d789fc82bb05743a989e30b7d0ace32988ca82bb05740f387db19020acc0c08af08567079c3ed828318324f4c61d857905162e2a0f3c0c70bd505760ae81e705a20acc2868ae885a32bac1418c150af20a2c5c341e786c6257c0f38ae1056704acb8493c90f861a54bac41e786c6079a0aec15d06c606043a985fd03cf079c734415d870e1d9c0ae81810705057618a889b10520cfc141828b0566060406a8b8d02b90ace0c0884e828f051c63c4297a9325522113c5e305a1028e2bb86570caa1564395856c800b15942c1884b21521f4444480a30212043c002405180a2015c8874225852e195c2e7422194422b9c32a8b54838f031c0c3849b0c9a15940e386591d3a1ae20e3c21b06e602cc11f9727030e031c1cb83b3056206b635c849b2bda1aa20bec4cf0a2e12ca0aec9d90aed05362b882890aed03de0bf84e1141e03dc195814d02ee13ec991910124624834300815d20ca03bc07492372186094c24584090ebd057630084111cda20843f0885e829b0e9ca5a80d5038103de063817f141e4ddc30683a70e9e16340ab815d01ee52d406880cd01aa037c073822728862e0ca0385a90c8e053423f84810fda14d40be820b02ea5b8415b878f020905f619382bd142222ac27f414d90f2472491e908f064e0acc09dc14d22e903de0ae80c702fe283c27084fb02fa21cc09d88790cde071c91e9273211e4884293832702a64e948ba882105861e8407b9200827705f4439817f141e04d40bb813b02ba4ddc1d38157016218344e788ad064e2e0c2d486490c620af4508417d82fe283c27d813502ee04ec0ae870b26ee0e9c3a784e102ae1b940be80b1139e1d5c1ec80eb0cfe0a2462b417d818e21e4337923d24e6423c193841102a606b48ba9201056600ac13188d324410576063817f141e0e9c2c680e301d20214045817d0a8e05743ab822110f219bc136946324790576507937710e605747aa82251705057643c866f02ba445c9108253109d057646d88030f6e3b340e3852702b9236e46d85630fba029c3498a910f8d236e41f882313f21a220e3c8390cce071c2df47318bd6170c4fc85fc81b30ddc1ac873101b202bc2eb48d78ca61f42465c36f12161f448548889005e4ac40c68171153605ca164c2c914061a643509288917b126c48586ea91730a0425948b78ca61342455c7332819227e29b802304864cbc026479b946658fa2ebc33d27d91216059847f29165d1a238c4c126e2144a0f2c7191e161faa0d0c4110056079407b85d7102e11c43cd8799266e1a340d08ec9090a4ffa010c0211f8d067e010819e913b00849e241c180420702147c021051d031e01080c68d870084361488d804223921e7c021079d220e0108faa90fb0084b34487b80423e6243cc0212cc121de010961890d3))) (q (ReplayFast.packedGroup 6 0x5a920d1c11505ea074c1b9821b047e0a6c17d80e903450abe06382870bd60dcc0dbc21b0b5904560c180c705d6296c0db8317063205fc24d81150bd6086c260829b06e615b41cb82af076a4e141ba82b5276d0456420856d0c2204543b943bb8cea1b8a177d5ed161906562b480c680cb06540f18064856b0ec415a80e305de3a640f786ba86eb0e7487992e706ea075418282ee86eb09b4071827686130434af685310b7d0bae3aa81b70632296c08d867303061b0c175864f021a45e2175c31914b61d5436186730236043c8bc42af84360dcc1ce84c1053624d40db874f077a0bac37280df13e106de0db872303aa074c467839d14b605fc0c180c7055e1ae41848661276e086c1b9829b01ce038c06f84ab0a12282411f865f0052011c252882514850c26308855306ea0ef430142af8306031c0bf81b70e46233c157830886eb17c47444309919e0c1caf487b50f7e225442585d52bee0ef413c43078ada0a1c2f542af8306031c0ea81d314b60e749db821b06e60a6c07380e301be142450492d7047e19340148047021a209452187d10a46129441f41b794b60e74378817f03060ecc1ba833d06120f9c260830703960abc1dd81b689ab17ac2ea866104f24cb41c98aa8836f060c0bf84d5036a06dc423937525cd1356337887909aa5d3c75380ef01d2044c3d085c6855f048c378856d0aee164c2ba95e9021a1ed43df92b1112a56cc2b59375277e19549688525055e453a1ddc39d07660cf418381cb14b61bc41d9833d06120c1c0c1817f0776585ca6d904309721ce438643bb8246046c1dd93752832163caec8753021a454c271914a8b1f0a1c33043bb8cea15fcaec83ba8aff17549e482788aa7195430844ff89fe5d045f344ff8caa194c5c044d5a47207c48f044c1873a549a237d5ed0b7d114691c81f103ea478401e9060882715b42bb87dd0ab10f9e1319472877f15b42bb96a10b250eee35c93c90c050e8e145869286070c0c8ab841b22c10c0e207840322b50a3e1ed96d1101d073e09881ab0dce1fe20aec10f0c9d034631187832c521a4a05ac0b502ba05fc06540cd8f6e39e42e040b582fe034405a815d060603342608689089e0dbcb55857f0a2505de1bb8243131608fa068c0d1019b02d40ae8303019a0a0c45b40d1816a05740689377018e1d5a068c17f01a20c0c05a8689020b194c35a40d1860605fc05a86890ca6057406840b582fe02d4082974702ee0694311830302fe13fa0bbc17f02ba0702068c7d1021a0344311410582fe0c0c05a864d0ec502d60ae8303016a04140bb83e70aa64dd40cf41778aca215c69088ca820b0c0c0ae80b3019a19340bf80d1a58a0702066c56506c61d643e881cf112a041c404828311c60a2c416859106261ffa05ac30302ba05fc25c80b5019a19340e7889d09a903360ae889d0d164a3c34f8450816b0574059830309720e9c2c780cd039e1934ba380b523aa42dc4e7811b02ee058c068879b0209073e3e8810d05061bda066c15d02fe02cc06689cf038103360ae83a70e9e055c06680d101b2087c7a5415d8606073c237817f018e104c14782790b9656ec45188090e6209e450d815d0b5d0a3e20981cf074603541818157077e086c33a92e725d23ac42e6834307762ad4961828f12d21c2e145859287770d8c2b28877077621dc8eb8d210c06257425541cf88de05fc20983a301aa0c0c22785c304361c2c3f583e70a2654bc44d888b12161a2405981cf139e540a385c17f1436219a237c289060605fc402441381aa104c38588ab11a611bc2fe838111f61702469c3030aca22ac385841311a617f4415810d1a421f44199864d0ca6592441181992e8d234e181856508260e0467688cb91f6193a385c70b143622ac3a9850d0b8122ae14484128e17035443583a304362ad47589323141d104e181817f08261a2438585c3100b19543b1c7d1021e1e0a385c1390c4613feb148782882705fc181851301aa055c32982470fa2170c086821b0c4622cc2374303818e22ac20980d510d6048c1d1830302fe1a4c27f82890f8e17ac10d846f1d621d8c308441382fe031c34983b50a462664add430382fe031c349841301aa031c18183b502fe210434989e3002e1bf440094a925521f1ca978522860705fc0638693074e283c45580d510d60d841818eb104361c2a181c1230dc206fc18188050f8d22ae0bf80c709251b8e3718e888fc339e43df889506de52bc7838da885670dbc3f082b290eb1a2c050956c8cf70a0c05240bb8cf655ac9e4954f0176226a159c5830e8e158c329836f15860aca436d19f02a2417242fc2bb10be2e5c33d8bf490bf030433c8ba2909b421c245902c8407080c2118421081241e2414c65310e9080e101842708224992410d1c5216246e23f6cb531b52230470547e18b065aaa3d1d1bd236e10048d747a1a45648d422d90c08ebf24cc0948b4e8b3b194c2ce890a8eaf3ee4a3347418bd22352395ccd70cf233da38cc719199e19f470247198cf619e4661470591da364a262c283196d028605084c5196919265f28ad917e223b45cf41659b2232a46c98165165d18f61a9890288a32274345928481370874055809b08a228722f1c587068e086c10f89bb2975173e08387d0829b053414582870b8516f629b8a348aa74dbc1f344ff818e1a4c249828b0202) (q (ReplayFast.packedGroup 6 0xd8c3db9481167d03564328b44812f025c6a987f903022c841c288fb1abd025e0c187f881131b3443f40739aa6366c4a48b2e80db366c6ca94af1b39014619c805126b2022422381cf00da0c141e983d70bca0bcc039814100320d0c05b80f128860b22036c2f326b20144044844501aa0cfc27984f7088e01cc0e7941303ee4c8407b806d02ae4f4498f81410032060c04b8327042e03c4a2182c910aa207210bc477016e214c7824097830600640fb8321042e03c423b80b710a6398c04b9319138e4b9c9da4217949e099c06f826106b20df412188550bca19a49da8643138d055e0c0806c826b1a84945406d85e64d640288089088a035419f84f309ee111c03981cf264201b41ea847702ae04d42a385fb0d95055e17980d500e6504c990931f042e273a06ac15727a23ad204bc4530c8e09ca036d35900a2022422281cf05e601cc990809701e20354036821784c2085a04bc0c7067e4d640288089088a13cc27b81cf05e601cc99085d1051a151c04b8ff4851b0bcc039931f0282006405b821b042f06141d896db06b10226028935907ce4c9404483d903020226179807301ee0cfc0df812301121b8427c828d05c22c8410b8d6485c30b9c3f887f50f6e1f24170838b2b6605c42c08de085c316642b48b471cf22cfa146c6f303561fe42c18f7526e5073e02880f7067e4d641798073037e563c30b86150406133c04440ff91f61ee2044c1230282040c27e856f0b0a1bcc0d587f910fa4dcc3e287f305ce0b840e7829101920c7c044867e80a30cfc9ac82f300e6518c0fe88ef2942014445385410a8616142c693f9263e4c7407f8185018e169c0fe839706e20c7c806835929925b1cb6740ff8652031c2d385b30dba1cda028c2f300e603dc081814100a20bcc039810302820cfc0fe94a10b4e23bc124935913da23d42a380ad07c501460bf818100a103de19f82f300e6162c14680ff0d8203da146c58b00e621cc2f38103028103de19f828d0b160bcc03980ff28260c8407b838c87cf4c9410140f7820a060407b438d851a0bcc039833f0b160e941ba93d102820e34a21877c871b1d3c1d2900d003206142c580f1016e159c2cc43758b160bcc1cd831d1ece03fca50428d867e0dd42c582f307363d9c3a78073076255ec3bd944304c61a04357969511860d649e8828c86eb0cfc17983271242162c0398141020656342f3433f85e6051419cc18101690cde0708776861311bc33042eba6e21462171c4b1108a4644225425f916e210a10ac6e7071a1d1c14892a90fde0cdc3fb876b05c6211410a9576839b159429780ba827301c431b410585d6060c37d874f074a40344a1821b04da14ec09c837701360364039886b04be04147018b4b06623682082c25f05d6060c37d874f074a40344a1821b04da14ec09c8377013603640e6810500de0a2c5f941058df61d3c1d2900d128614ec09c8377263204140b4425f8df61d3c1d2900d128614ec09c8377263205a404e825f0aca167409c82eb0306086c3a783a50a760ddc37d900d1286026c06c84c1263205a404e830904be0cc46aa8581120a5b243da433186ee2a7a12fc2eb03061bec3a783a5201a250c10d826d0a7604e41bb809b01b20734037825f05162f9a12fc53b05d6060c03783a50df61d3c806894302720ddc98c8169013a158c54c87bb104e112429d82eb030601bc1d2821b0df61d3c806894304da04e41bb809b01b201dca3f81cd263205a404e8683094a1194231864d078a09040d8825f0c6603b4452844109210c2617581830df61d3c1d2900d1286086c136853b02720ddc04d80d900e621ac260931902d20274184806f16aa0b5c30c430985d6060c37d874f074a40344a1821b04da14ec09c837701360364039886b09824c640b4809d0aca0c2459883392e1d0c2609c83770a760e9437d874f201a250c98c8169013a0bea175c6fb0e9e0e948068943043609b429d813906ee026c06c807310d6130498c8169013a06fc175883b0ffa148a175c2eb09361bac17dc5650b390bae2c0816710461ff43e34167871604a49b987c30f8a1edc3f9890505c220fc198856302cd036614d80d8856b0d8c1b685c2855f0d9c1b08622826704cc41542adac9e0ab2126c5210ee508c630189490c4107c61da87c7129221020e9c2132a8a082a0dad3312665068e3d18417081646aa0cdc75f126635a20c3c183022b06d40d1819b14b60454301810d0fa219343298187086d04560e9889b02fe0454370876d25ba12c20e9c1a306e64b8c0cd41a3836a068c0cd81150dc2074c2bb856b06de15940bf86550eb209342ba41d394b6068c0e98319022a014c91d81f503e2419485691e283a705fc0cd856506de06d452d80c706121ae433086030956154c56141b5822a1c54381869083470c5c0e5811514b60e5c1d986f1067a0cfc0bf8e6b171a556c1fe80e301ce1834108820b1d4a17840de88470e1210fc456419b818e066c2b681cb022a05fc24d9607076a08f438a88410a2e1bf20cdc0c714b6184408a81e1021a066c0da81d30bd6536c82194cf03462d0418c86c283a704541cb837304362ea497580df0c1a4be44f8850928cd06d601481d305ea168c0d185eb06e6086c17d41a383c208a4ab19043299e1b640da8451046242720cdca5b018e18440868115055e0bd40d185eb0336) (ReplayFast.packedGroup 6 0x1de4145850486ab39346df87ed0cf62d8a1a7c4af00d90d0e1418b98867f073c49684af15610cce2868bc486632b545f08bc70cf6300a155c45d21690a7e9fe874107bd09de2a284c9145a008a12cc0b50309080ea0c944f04d906ae1aa946682cf080c0f341338b2629042b9407d84b209dc0bd80b500fa1ae42be8133047a059a099c0b500fa1ae40bd857d03c204cc330827d0dee061c0b3c82b128e193a099c1bf02f615f41cd80c712964e9c415847d02ce02740d5407d82f607841cd874f016a031c15581871426220c0a283311102504c9ce8f7d0026001c08b813306e6086c23e9319141203b403e8043048242dc04b407d80fa0a7ca33413383c202d4b94833f0afa0ccc52081328667043488d433182f602d4155818711060784063833306620cfe14385d4866307842be833086672ea423e80df03550cc62b295e914822aa43da8333256259240b788fd02650aae0bd81e1016a0aac1408845105a15f452042f3871e2aa2155c6df047a2ae44c6427784b202d431086a90aca09dc0c39375096625843884277816a1aa412c84a30b02188452087ca84b302d41cd893d0d52296c3e584a30b02251c3ba420384fa210a0eac603021a0e2c0948aa72e7106ae10d839706e64be40c38169140e3e2a0d4c1ef0aed0596af6884282bf04340878c24826357b425541158bfa1f7441140ff8a4e01b207bc3150b6e0b5206ac445040601b2064c74900d902fe3d090bd08b242fa04bc441114a01b2048c97f00d901ce1e3806d8122032433f80731b3e02fc6cb806d12422cbc43280971b2a03546ce89470b02364a05fc091019202fa036c091019201b406ac0d50122032433f8d9501fe343407b815f026103fe04880c901aa19fc0398d9f0f660e941d083a7012e2cbc094816481ef024406480731b3e13bc285809726ea365a06ac091019219fc03983a91b3d01ce04880c900e6365c05fc50d1b2901ce04880c90cfe01cc0c08b2e80e702fc0398130817f03240488d950b0605ac05f809701aa251c6ce40d5819202446ca867f149e12ec07b407382d6024406480bf0e4a01ca05fc091019202fc03680910192133c5978d9501aa240461f801d0f6a4aa4aa48d9281ab02440648d911b26032404884cf165e0e4c47688c5048e32a405c87e5187d02fe0648091099e2cbc33f80bf1b3a1f6c4d087b5256256cc09184a702be365c25d870905cd02fe267856506de03240488b2f13ca364caa492af0cf2226c05f80bd2792295432a87208193060c26786f301aa025c1c58129018e119c0d480ff035607344a48583197a04c45548397019103fe26786f301aa025c1c580c708ce15941cd80ff2b161d44b9a80c9927a032207fc39b018e119c09895ed01920dc41d980d5099e1bcc04b8129018e119c09895ed019203fc9e8819f063a0dd418685570c7209da07fd1a9063a0f3c31c91c681ab031c2338565099e1bcc0d48115197a0e3c0e681ab26ea1d44b9a8c21103e0322048c2590122131407f80d50752075212cc09104b20a241418c0e84b307541bd80ff01aa239c1a395350d66137404b856304b2200c3db87e92de2027411f819905560a0c0ea80ff06f654d40488c8f0fb6069416281310c724e645c9425983aa035407f84dd11c6025a0eac283099e024457b8cbf12ea32e436b80d98512200440192b104b10356179809105063302048c28903aa0bcc0488c5b1692086c1c280d51bf21d0c6ee80d91a4e186404e92cd05162f6a06cc38505e603546fc8743115e377206ac38505e60cc44aa8d2681230e9407f81d50122239c3d98ae5183e244440187b72bca3152048c091100603641b080ff03aa4e3498980d5012d0366048880306c207547328b4681231edc0488c59020a3494af28de88123075406c8105067e0d0c1c28090868707544458e890c9a0364082899d01fe347425d8484867f1edcaf48b0c81b3036457242598b020e1412c8f1e85e70a2419f82f3068619ec628434385e60d841a192b3012d0d0e1a182f306c20e1c86d948286870bcc141833f0cf632da19fc36125aa0a241b084cf18a62cf49598283012e32e43a190db1252377a179c0ff03020e1c47d8b3e83ab060407fc0c708ce0d8c26786f305e61ee407f81d50356133c0638467139a1bcc1c296c1026103fe04b838101fd0bce7ea875083ab0e1c07f4131826207540c18d9a83ab07546f388c1168907560c0813082bf060407b81831b2903de07b81831b222cbc3828ca881ef1f6c07b81831a1903de2af85692bca1ed495880f72a6e0edc1bd83991f3a060c37f86b3165e367c156850d1d6656cc04b8d970172048c38381d50a06057a07bc18301ed0bbe29a974285cf161438d42e18ad21d34044841f12fe16541fa85b30b6209ca044c3db2da20222146c28d084e10748ad428da072106c819427387ee00440098510825b1414139828d159204b456a428d825604a45dd425b833645f488f825b231909ce73f912484b7078c28241cf839e0d3a0aec10d02b9085e0a2884700ce0c6c04641cf839e4584200915a839f102c0e741a3834646f48d684052369073e20b915682af21fc06340f7987e364c1238d9081b31b5c1448941070a200440192b118a6160412d40d580c20a2457280f711360a0c1458af7159a0e7410d8ab50982033c59e80d92b760bbc06a8b4881ef))))) (q (q (q (ReplayFast.packedGroup 6 0x2062ea818704fa211201ac36f0aca00d435486d308961ae44248215111100d601a82dd2bda180a01ac583006a1f2caf6882a806b2904118402389be19e42b54015809617b41f1802900963ad49928429002a185c21780f100464c4403b871f016602c423c8ea50592025447b803509924c5a01ac61700ee11dc0068913262d008e2f6804b264a10a400a802307c6185c217847901e1008e99280150852185c21780f1010200a42f6804b0e3e3ad4992803503ee008c13482630c2e10bc28382b7037a08dc07e8116810300a4025871f1d6a4c9401a81cb00463aec040808508ee13cc4be4085a64a00542148617085e03c2040c04b0e3e3ad49928035002a072c011826904c610a430b842f00ee00a419c80f1263e05041ac8019046e02da011c42905910056025932508521c7c00a826b0592185ca279495002a0984133802900963ad42f686170112250c01181bd04720a72011c295056e55ca00ad495006a07dc014804b1d6a185c2f69311002a008c0408469010a13d4049858d091a153c4e281bc812700541d08035009607dc30b842f0232141a042c617289d02062f69325292a005401184290c2e513c988861701be058c81e84810a0211345134023a622185c03b856708ea513c4da87150e1e130c345864b016a036a00ad3110c2e005409b944e802b012c75a9311002a0be40ef949500524c94214803503ee185c03b871f0046024c04c882501023a9447b82cb0e7a1c9c0429461289e022627984f710a902162b385bf096609ec3334081812608d41b994610ace115c0c2401584ce0bfc988400d8c2e01dc0064013802a03bc009404d810a02040114013818e00542ca819506f61d840ca80c7002a12f41bd84bb051e0134009806d0e9a4c1c326865d0cc6060400080890a0e046c16693ef0fb6074c3634089910a114c0089348809b004c0638015097a01b425d819506f60a3c983865d0cc601341cc84ed0e7e1824075404d832a0dec00a80c7260e198c32e80ed2e4e1d8425e84bb051e1614009806d0e9a013400893ef08a6153c9be84c7138228bc1f986a6809b031c00a84bb032a16143a6837b260e1974364866301da5c9c3b080e7030212f4147801300da01342a784c704ee06bc37d81d30c7225fc992847b0a4e1922026ca95047e1f540268a19264a4bfca3488f326662914828818f10be4402026c06d284e2adc4bf4013832a0dec3b08013032a0dec33193068027031c00a8595032a031c00a84bd06f612ec147801300da1d3431e804d0a9e4c1c32e846d0302039c229823f0012004400c82c50d7a08144bf83f72666566c4d5831b0281013600a80ed2e4d004e0ca837b260e004c2a28015018e14f40ca80ed01ce28b425d86ab12e619742a4825b097a01b43a687db01121cd408d82e112fe0a3436483f3113e008c0d383748027031c00a81950d5625cc331865d0e9a12ec29e80ed01ce1aac2a484bd00da4cbc36d82c7058a0134009827707e603aa009c06d04e603aa005c00b0026023204fc53714b10056063823b032a0dec48085990b0a0054042808b00da4b6c14f80e4802b031c00a823b00f6060c0c0892f12020dec0ca85990b0a4c1c3318a6301c619340aa8107021e027c30d80a10a2e36ec7108e0703f239120aac1550a1a145c1aa415582aa1ebc3d892a90f6e068ca42828b17ed068e6d88dcb2a922cda0aac15507020df45b5409f847603a43b780c7002a08ec49781cf0306068c18681451eb210f43f2860f013e0aec1818875021e36fa181c33306610aee050851705160cc2050c10f06a9027e1db80a1013e145c141872a8347068c1f2806b283218dc1388303074e0aec1dbd1670d4245b21d3d1270d2e44a2181c271029e0c0c8de90a5104246bc22d871886071a8434b91be834710f40d1806c839f0214043803f108e01b496d86390347073c0a781a28477065418180c50eca00541d386090c620ea4acc807527de08ec096c12d029e054c822423b87520e9c0ca8303018a1d9406380150c1218c4acc807514f203c4a0c892f06f608a498387610a9a08eca1e86992122498494a9203239a236491143a9832a292406343a78606032621f80c8812f185c305809685770aec095809e8743006400980da8607031c1bd8901067e17a4a328303074e0f8a181c19506f60c0a1c6c0af267e076219fc19506f61d82181c0b31021096e0c180c6825b44940a89036802b0654063837b2d1654dc480930703020054a4d885314c60e84a324015818e0dec09682ef030254dc39a87db0236293c06280e90f0e005411f831b010a02040a28a32818b107c223806c802b031c52787db2a6e240408d837b032a04b439a818304b650641928181125e166498395f901c603143f2888f0606005419f90df10be459a00ac1e300290cfe870885f13b50c0e06387db03060dd212dca0b00da0dd4181412d818e1f6c08d8901032a0dec9838a4f2a6e5a2c1cc838d03060ea419f8609212a1894305818100da0edcafc80e9018a08fca39814504b604b41ba8dee876f0dd4464433f867e0ea6a4d885314c651941d3c18107430024003953b01e10cfe19f86130e7d0cfe08d833f141a01b21c6c0c70fb6189c39f86150c26046c4438a0b07c60cfc03643818702148428b8e068703148428b8dbb14a639121bec12b1c26371c33d8e5886eb) (q (ReplayFast.packedGroup 6 0x21fc03743a7966e04a46ac43a386722db21cec1d30132419c819942d029e41021c4c5811d121f049b9438198ba0a246d0437d848e387a187d6c3061d0dee8af82a724d10da61b4818f03be41d21b4d07f042a493a155c2ab24d242140e792528583195c160436786ce07cc0bd907a86cf42240fb926c86cb423c93981cf24bd0d8e1b1906d046e42221b1c06d02f6495a15dc31524ad0aae155924d03be41c2155c215057502fe3d082ab017d04f609e806e86b30d6492a820320e90d6604c806d210d099e062950d04cd0d0e299853506850d5629185b507690d0e9d784fc866f0ddc45a43339e724e32198d4af0eed0c5611b81a724d90c0e0768a3485ff4aa41b240b5816a031c170836f11060bfc09b828d021e52049ef87d10f6a1aa432686530caa4aa401086eb0baa02cc8eb82e285ff04a417f810f0f110bfe09480b5018e0b8444182ff105657b428c87cb012a00843de42ff8fa219542fe864d0ca6208c05994310f6a4ac48eb82eb85d620b2170c49b02521f1a148c6b50d890676780832f146e06940f080b504520a84063849b0f8e210c094819d0dda08cc1da419d8c6245f481f802b033a01fa0c4d30d157d04de063815d026e1b0c08d867322f104de063815d026e0624308882b1cf21ed405a92b10d720b1498a863f004222320c4c15d018e04dcb1487c706ce1434a4086fd0f6a1efc01092a9112a0ed4a978188826f1dcc3c4864f0aca1f4414881370c9a194c32a81990f2e5d1c2e04131894604c429142cd859a07dc17042f9a10e073c93541358d3e04d2170d07f02f649c216fc33b2849036e148836901b50b7683a81a720fd0b3e846823720e90b3684681f320fd0b2e888823722090b1e8628237219d0b1635c8f0b10550aee83e818f2109059625981650ded0ade0098a068473017424582ad04710abe1778bcc852f0a5ca1c405f80be0b7c37a42ad906a098a151c00707c1036606c8dfa853f0a7c40187b7290a317a14fd38d06722b9a12ac25504ae094c8cb4255a1ca0954874429d85260ddcb93821b0df6475c1ce857b047d0a5e0fe81ff01a90a3e1478a67052b14942b589490ae50a3e5338574851b0a34574879503060a2459a428d851e2c4c3ca801316ca15941468183166a0a544328ced164d0a560098b65051e2c4caf68b62851b2d9c1468794851f1e5414a828f16ce0a24574810505062bf2146c28d052b060c59a428f851a0a24574428d80262d941c3828915d20a0c57e821b05162b4c14688bf16990a3605992cd12aa2c4a13dc5752ad615aa13bc27d10a209e405d85d484e71be422596af055109ae1bb824484d3250c466426794ca055404c921303c6479a03fc3ff00fd098e1ff84b484c30ffc1e5425b87fe0f32127c3ff07d908ee1ff83ea84730ffc1f4406d883a01b211bc41b00d908c6254806c843312840364215883201b2101c42300d907e628a806c83ef104403641f3881e01b20efc40d00d9074e204806c839f101c03641b3880a01b20d3c40300d9063e200806c82f7109c0364163884a01b20aac42100d9052e30e806c826f0d9cb234119a662080a08bc60b0431003e0ca800e81fb177c0a540eb832a5bfa072c7db018d036e1c4824e81a3004c33640b1802602c405bc28915d502c6009838511f613a2050cc73051236ea04ac2972bd10086010858b014202542cc40a181420084ac5834706762484ac6898310ca05ec25d84bd01da3ee40369467048a02c428f80b7051206ca050c0212b160cec4c18569125e4c1ca9a86cd002612eca0740958042260c2c587010a6a159c4da84fd00ea51a4010870103221cdc39f892110ca02540bd84bd05ce4f44192949b01164bda04cc41500d9008604a817b018e034401080a10202248404c828b0ae9026604a80210132028408089770e1502860bd8095055e026449080a110b20eb440092b101b61ae44158fdf0955036e42c895481431ab431185130fd6160452040998042031c0bd80991242031c24d85230b0205ec34980950c220d7415187c68133040404c4021818e00840bd8693012a1844490820d1086148c063869306ba39c424d4021939a248401080950d721b4c50b87948043036c04a80a11242036c1b18021018e025436b8e711006222c0c440db924202540bd86230f063b0444492b108e21ab2050c3370ded02661d1856c812b248404a817b030902562c5870110ca248404a80990d9e166204cc701012a26bc0c889830c0a562c19d834501325b8c31a873b059a2484ac6886501de27849f789f7041502663808095013226ba04ac58b004a1c040bd958d2b160d1419d83471242260c3ed80db01ca1cdc39f86d10142519c95080952c7103960c886050c6a1b444c940db8e02562c1a2833b064215e4167819126ba081c0368507285a03aa05bc06f077209f424e8c408163136c0f98af481430c8416287370322181450240958e0205ac04c87370da20b14163958d0fb60c54190858b012a02842cc82e70ace4f44a4d80c501d205dc145828905062df2050c4bb01de12f403683db051a043c1458342812b05ac0bd8185062a05ec3ed958d012a0ee403740958fb60c54190817b00de0a0404a4099ab1a260c19081910c0a511a04ac17b176a2f144a385811785024e28f806c81130e2c09480890a52274a044c2ad0e522382042c5210f29) (ReplayFast.packedGroup 6 0x7c619c80c703e2126a16fc33904ee05ca051c317028e0b7c05183b106ae048c1058339034a02041978a3b030e15f41dd810702ce5ce43e8838f0caa213a1ddc317028e0ec437780c705260dc47f243b1828e0ec41b983b286f70dec32f43b1862e051c16f80a304160cbc19c957f076614ac9ba8846865f061c19c80c70766296c1b981ad02ca55fc098868b03b2156a18bc14705be028c105833907660dcc1b8957f008e4f442834309907e091c29140a38672031c2b685750a4a57b42c9837102c20a549f1832f0bba176cabc80a30b9d0b7e5338147818e0ebc0a381e100ca17849f182df032e296c140816485bf07842f086330b664e4406386e925d6039c06f83d31d5e11fc43c89e8832f0ce414082de82e70ce416f4147875e0ce40448173063a0c442ba829527c6176c2f083d52152423c900809d146a051a0b9c0890762186c19c80c7035a04c42c0831707ae061c1948037040a06dc1848655109642a4444809d256205cc05c80f104e2127c1dd4173867205cc0b7887d032e220a18bc339018e06b4044827d26e20c243e187b7179e50c4102810d0b25022606388410ada0ce4063849b062e0c743e380890c210c2606385770bd60c7418443d7818e1644191831d02c9059e0638166832f0e940cb43d5818e15b432986550ab25d1c2bb425f818e097a1e9c0c72a55047608e8506862b0ce42ba85730ad60c542c942fd86720bf215dc0c705750bae19c82eb0da50a4618e89590c9a0a421e8d37101e90f2e1e585ca87570eac12c42fd8d7203841464265ad32099417e912c87970ce42ea8fdf0bf90f1e107931101a90ede063866f10f248f2147c339051d0dee41f95ed1071011e1058211008e55fa156c2ad04750da6a4a82430bca519a1acd1f902aa02648f342cf8406026482581e320a501e61ac807882f70b3c0bd806d24b90c2e1b2830b0c610d9631c80370c750d66101809920e10c9e1938fdb02f63a02193c20302aa3a1209dc36902750ace1c982b2862b160c5204303a376139c93b42f9896e159c21c859901d214fc9874291863a0a42053c5d5014e1baa16fc82d09660aa44a4884482ff164441686f7055205fcb3f884485bb087c2a5947285ab03bc09f42c18da6231c35c42bb8c463a8c34942ab8a4a14842ae42a78eee1484259422f864e05d20fec8ff1701073e0fe94a0838707a402a94ab0e2506a601581ef00fd051e11681a8823f0c5415d81f3249103fe913806d20b901e607f9252806f178416a814723f200dc2ef85db0c5a169c0f081c3041651b49419255243a49ac03c87cd0d2a1a3408f928483870b540a385df0c5a0804992813a80f30fbc03c41818d2a49d40d39260828f03bc3168147264a177c09f4147806e18b431585a7115904fe16e81f700da493a039c2df2b9d00de01b83b700e5017e2ff805e806f04fc03982090bc217742e281e1209e00dc849413f80e618b403640738bbe082409f807303c24c9c0c090750c5a176c2ee887f0bc2177c2d393e901da4ccc51a93ef0386051c0a991308387054c8ae4147845e024c0a341818bc2177c2ed85c524be47ac885822f018e03b451a90c910f2115436a40738c5a176c2ef85e1027e01cc0c0820903c20d94927907523d600ac2e987cd01ce1a34777910a830307fc90a40738c5a01b410485e10bb617742e281e10302413483e907b006f00dc03941818c5a069a09fc2090bbe18b41ac40738ba6135c3e9881300e60f4209dc2f920d207dc922411f9d92092c7dc40ff80da4212039c073023e03fc18e83130bba176c07582d52506117c329806f03020b5c2ee85db01d61864037407381fe18b403983b70bb617740758302823f18b407f831d00c217742ed80eb08aa0b542f084bf08aa4a0c7f8865310f2124c7318f5c81ff0b542ee862b023e03fc06386c3250d03fe2f082d5023e47e431680730412177c2ed85dd01fe0b0415586530cae04fc08d813a827f34fc0098c2482770dec15381cf206d03fe0e182d5023e18b403982090bb618ac09d845f0cae03fca5c80df21a503fe078818302360c9c3f3812d027e14dc07f8c76827708240369082823f070c31684550412176c2d485a7078e0f2c80884bf266650b4008800708a60f340308585136a047c847813b23910f362c284f10b2e22ea1e5c62d079601cc181c6530cae0c0a1e5c5db0bba055a1e3c5db0bba055c1e386570ca618b40398303860631e21e3c2090bbe176c31683648387176c2ee81570bb618b40e182092e620f2a160d267039e420a0e1c62d2e6218ac1e3832708be195c16d862d03fe082416a85e103c2070c18186570ca6115416085171911070e8fc80790f9a1a341e680df0386073c9ff9056838744340e19216879b40a40e790ca879701b40d3907a878f18b43158183033d0ee628782a51f710ede31682090bb601b484742d58bb60b542ef83b70d3e127c35a847e85ab1a7c315862d069e0b541db83c7077231921e3c34f1072060c1a782891b510b5616a862d078e08c41a78380878f1a7c1db83b98d6a28d214fc29f18810b561db862d069e17842ed85dd03060b5443d8373048257b432f831d1f610b563e88107021a197c18e82d4876f0edc316823103060ee21dbc62d04620edc1dcc0c70a450ede3168231069e17842ed85dd076e21fc7019747051231ba1dbc5db0bba))) (q (ReplayFast.packedGroup 6 0x2224449838b25621e4c0b883cb1d9a160441d4005809e09640c38005019a0ce406388410d52128c1c487ca800b013c12583ab0672031c08080cb00de1ab42e1800501ba036c22740cb8202033402785390195036e01080da820303340278339029a061c0808e8911124ac41e5828709be15cc7ef85748203031c18340dd856a0eac28983390d5a03340278101063622a4227823107261a3c05c8264819b031c02783ab0672033424d806f03ce148c0c3836b0b021f1c9b987c30f6e52043b940cd8caa0ce42ea932d009e0eac2e181870bfa251c2e040cb809e0eac15d8063830e04da027c04f00c60a9a04ac331108501ce259861f07ad013e065804f0672031c03188451086195403982a9000b0db432a800480e7031c421839b127a3a8c37b406384fa013e42785cb0672175406385eb26e203343e14023804601cc09b402384b201cc011806303f608040ff860b06720dc40c48095146e4c84027819d0d8a0a4404e8768812b008c03181fb03fe5cfc04a810700c61acc802853902cd0256011806303f607fc241407380e60ce4492407384b201cc063802300c607fc0ba40818dee0254266407daad60f42039c0730246018c19c894b0046072c0fd816700fa53ec099856f0102175442782f30cc1020632a81bb240101f60b3802300c607ec19c80c70d16227426a81bb240501ce0319623004607fc029877e80c7008c305825900c601cc0c383192e8a076c7fc8a5b023901ce03182590046537c1cb893d00e6018c39282590672031c1df8287016a17ac03e84d480e7008c3059413000e579ca6f806304b2031c1b98659276e282402180b3073d018e011860b21c618cc08b82590672031c0318373146a090410d80df29be05840b281ad1f72156c09840638046182c12c8117006a438c03194a10c66177c063857100e60584088808110f202d48e440818672031c25c8861013a020485482e1239102061ea869f057101ce0638329030e0592031d475076e48f425c869f246d00d631c80370c61008e19c8185010201cc011803501d228d407180631752037418f8f7906a2090c40d83bd02f205fa06ec023006a0dcc07480dd047e0d1c1d940dd806a01cc1a880dd068e24f206ec03506a2008c0718ba906e602040748339048a0ecc1a2839b03e2295c73e817911362114266954905510206039802312960962039c023006a03a451a80e300c64e44319860700e609c4063825902f21bbc0b24073804600d40748a3500c618cc2d880e3272209c4039896f02e501ce13883391106051412a817c80c70ce4031807300461bb40c2407380c600d41038209006e008c03d807304b20dcc07481b703e202d4362814680e70ce416e818506e60372031c0350116082401b8339018e18c4302806300e6064c492816501c605e2031c037006a022c31886050b62071a011c0350046020403180370412022c31885b10c0a01cc0e3c96f033d01ce12c80e300e605ce0bc817280c70ce404080350046071c0a284e10c7210cc21d83d31d5215c4031869f0ca20f52031d22124e648040f1860100c63b249f5824e838f00d4011863908720f4c0408ea9038e03a443041c7818e21e405a9195230a078c2094081806a008c04081c704b2031c0c389c90ae205920e3c0370412022c1854081804602020c9c035006e0824045863106ca08aa040c12304b20ce4063818714b605940c99375010215f40b3838f04fa2aa433041938672227413e857e8047008c0c982592c1e0e5419e80532cb9064e12c8035004608240f08ea90672038c03981c70042220c0c941c784ee071c359973e838f07c413b9005020e120a0ddc655045a42a20a3d5f50465008e12c8725006a3aa419c80c70ae2008c326869507aa0a1c2f5884f00fa061c05a857e804709640298339018e008c11e8021077a220c0a2969b2391008e2b8833900460a1c13c85d5109e0e5c0c380b504f5008e19c80c70ada15d42b58023037504ce40d86de806b00d412c40db8672212c44492b10512079435640358672031c01a814701b6061c05a81c702660ed40108145127a466c823828f03d215b2099c035028e036c0c380b5038e0b0409987bd127a0752099c1870e4a0ce4010807d028a24f42be828f02650b063928339018e126c225802100fa051449e828f0ae9071e0c38339018e09ec36982c10baa0dcc9758ba9038e037c0b442c18672031c24d834d096109ee3b380c707264e14ad983c30f861f2444588a10a46212c1c140db806a09ec06d423386721ae430182330ded066619c80c70332126a13dc23d06322274af940db806a051c19c80c704f6008444181451e8e24f48cd904703d20a3c2c985910aea15cc06d856c851f0c8c37680470a0d09ee01a814704f503d69b895b301e9073619c85750b5607342c8427b83e224f444e868b244642440f4827706e60ecc191831484ef1a2c44e80c7077e0c8c91f414786720ebc1cb839b072a07c40a38277108a0aa4416884f262a1f044254277867209da0e6c1cd0ad507c619c80c709360b840ccc3b50466210a0a3ca670672051c0cc820b179e07c42c841478aca299c19c81470aea54fc160414794ce051c2c882a9105a54fcaee86f683e3226c13d4147867222743458179074252fc051c0b5239900d619c814701460e5c1cd839503e20a3c16f953f0069) (q (ReplayFast.packedGroup 6 0x2b43be8347067627c404d80ab0032029c3378010813716a42d380a70156541c999947b02690046008811e8033169c5bf803480234d741808136800f026c0558fb90032034c053801126ce04cc1d2874f000e4c94a3c826d06a613d200cc0ab28d2001e00380ab01c205f400c40e1800e3ee40708b7f0031001e05380ab07ba001ca3480ab014e0c049ae82cc803303bc00c417d8c0a00d20bdc17902ef02ac0bb4179815651b40bd417781de0b320bad42d27de00a20b9c8470a0d03462dc80d129a105c68d9818f238505a61a7892c82cf4d741ed830107ba169c21a80d482cb0cec0da415d8f0a1f640e4414d82ba05540a6415d82ba074c04c924682bb05749284161a44e08dc919415d834e49920a6c1f3046e49120a5c2cf1d0d051e1088015042503fe07f80990406416a09bc3670d3a1a5493781f72115024609b81d3012104de91381a7245d047e08f869d24e2069c92e400185f20002012c025000104d61e6800082670ee40004131a616000208ec2af000100360068000822b249c000410d85de0002083c2e7000104062f1800081eb064400040e787320002070c2a5000103764a2800081b714b400040cfa9760002066c8650001032e4978000818f4fa400040bb9d56000205ad3b5000102ce2c28000815b161c00040ab897a0002053c4bb0001028e25b8000813f1664000409b8b2e000204ac5670001024604c922481130974042c2b70b49020609a8a5f24fd01f68488699210d01ce0c1800080c712242fc82ac809f3a0c000404d8ca62cc2014c0292076411a014c15302a244aa011d15b029e46ba00cc44301210026137813904d900168d484e52461000600282590002018a002c00900020ce40638005108a0aa40408842800b001419c80c7093600241aa400580120ce4434800500020ce435c80092bd20bfc3da400580120004002822900320024af487b525624aa403e40198cca02ec30140098046006401080050012252c0008339018e126c037861114fe1bf2011c005001200644a580010672008c17e86ac8047008c00c8021005229fc0708830805300140048019129600844334023803200840028009129600043118a470c7d0066348800904b2061c51880010046031c386811b0ce61b0c0ae916f0d421a748b4917309721d5a004c001018e002411780010012031c0ba8009003200141b980010652078404480290c9a194c02680b32c8a09d4122404d8002031c1bd402980020ce4063832903c202240d68e890fa2222408692b110564dcc2c0813080330ce40a2888300521a848e1801903c21a5c34e804d01123a24444889325621e4c00083392bd20b1431f404d80320ce40a28883000a0dcc063819f234a468c07684b902d206aa00cc339028a220c00283730002008c06383292342028c0cf8697010a12e48d280ed02d2281c5144009800200140118339018e0084441814504b21bb48e386a1238603bc82381f50aea15b42b9859f0b261594128400184b2296c039804f03e2000400c804f0672031c3e187c91116228448588bd09a255ac21b4001809e01cc0f880b50012006400280c7009a000485487d1013a041c04a8177075e0ac48e4409580e6027a026c019009e0ce412f865301ea1baa004c073009e00140918199009a276444d87c3012a027c00c8009000a0ddc0638293136e0cdcae182d0812b0ce41c895b304e50136039804f009a048c0cc81cd063e0c440cb404d801200141bb8023034a24dc18e930d009901ce04a833900e6296c0a2858b0736013c002837700465a3c3bd860d09f603540748a28812b0ce40398a5b028a162c027839b000a0ddc076968f0a361dea039c07301da296c042c0b523861a840144073812a24241cd804f0046021418893a7016a471c8cd86a100e6094c8e180e721d502160029727012a0e6c00c80c7013606c40d780a70af6519c14980b5010a4692053c005013606c41cd8377048a087c17280a3804602d48d0869d2345026e00c800506ee031c12185d7044e27f204ac9090032001401180c7126e0c7407489fb08e64b1200cc00506ee02cc00c92cd068e096418e83b28033096400c804f018e0aac14080951171006619c8019063e026c0a28021013f013c002833903e2276444d87c305c61afc175409b800a0ddcb11401980320d1c49e8a5b016a00a41e784b90d42470a014c023238d006600280b32e4e0ddc11f802911ee026c00c408580461a5c8d04019809e1a2c44e80a28013013c002837700460ce400480110032056c10e80ab013e4b34014808511ee075c0a080a70d1622740f880b5039a465c0f591c4814f02140088019000a0ddc004809f02b6087404dc39b057a0eca042c005043a02ac96681c1009f00141bb80c7009e02b4067809a809f096451b831d000a041412c8659030e02d41cb821b00460ce402780d328fe545c82391c703ea0a542ba404f800a09641cb81870df6086c1bb829b0f1e540c52882350e5d00160638005049a0014a57851d04b200140278187019a3a2444492b107960a1c44888710fa2041c854809d2bda021405380b50046031c2c0937302de15cc41580b9063a273c0a582310d4619d424a94f104e2088c16993252ac249b2042c00506720212053c0cd0672036c85480cb014d036e063830903cd032e0278259030e02d40668e89022a) (ReplayFast.packedGroup 6 0x39c01d8071012e0d2410d833908560e7c314830500e603d433a92a104d60af43589459013a0dfc26186470052048c75d80930aa202949e4970f00de36e417d8dac814b0a34948970f009b013403740998892160424b8931106501d601d860501ce01c404b839f00ea02bc1e49379134d01d610d860501ce00ec07a86290c5e090c04c91d7112e4ba428386dd09f61cea038c60501ce0e7c01d80f50c5e021c0748605048601d41a880710d0d026600380f1048609ac09c90b7087d024e049854f0206132c279809701d2021c13481d0812f001c21f89c3015e0da2049c21b000e056c1a081590692519432d4091870a0fe2046c153229902162c18aae80f30e4c1e084a680eb090c8eb95fa80e3087c135406d867e50ec0ab406982e246ea033c0b3013d018605f829e80bf004c037403f8d3e421a015d1f90056174c3e781a8804b1de4144815e8023177c15192fe8017001c00581670022002c01f800701d2009441e903c808b0d84515403b801603f40084023995e0a2c5cd40118016001c01d80f100460114039816708d6522c46883e127ca169c06a83272666004499283f527de01d403084f50a0e017c010832d061e0caa02fc0070076002c078804527ca0f849cd92e7059100ee01d885d05b20ce400585a707c2076403892ff291616c4a5c800705920ea4335821b02ca0e3201dc00b000e03542ef833900760f840248847000e024c0fc812d0462388201ed18b2376466c8238f470342473a01dc00701aa02cc005802526b900e630286412652130c05680cb004a5342011c0952939002e01c803b0016182401e82d9004500f601c90b1001700ec00580070276038c88681a7220900ee01c800b000e0264101803b02764f84815403b83a6026401c800b01c642c488140398016001c06280390132055407191068073001c062800b01c60b2a005c0390172001c00580c501e2008c04c8203073a07e400380c50276182401a8725037e4fd482080ff28b21ccc39a814b20e601e4352805e8047001c062813b0c1200d4078802327ea21b4399810727de0fea011c007018a04eca16812c8017001c011800b00d201b403381a7007600f48fc4067800e45640a79227235a0ce41048067021501b68588068807b081c01e90b1061a457c0a791b48077008c034803904a6069c02d800703c603a403685ef0c12071401d90ca80db008c005806900da0ce40a78007006a42c404891b50412019e033821680db001c858915e80d3002c0118007029a0344035814f02c254348fc806d046e01a4a2491bc80db00e400392511d7203a43ec834b058d01a60038023029a01ac0b0950d23f200e40df826704a6016c11b927d0bfe03a40e282c700771f6499b94cc801700ec9bc80070046002c0a6806b007201a49288eb902c21f64074950d266e0b1c74891f880d300ec003802300160534035808d03c200e41298237237a0584074950d058e47e40478033025e5332011c02300d2002e8588007012208240058f5a80d3008c01d8155013200e4003814d00d602340f080e9218e023c2d0946924b1008e0aa8099007206fc0038069029a008c03594492452496c07482672a1a17fc8638359045a00c48fe82190f4d01a60e9809900d218243028699249501a6054803503a602640fc80930072001c85891e50122078c104873317ee04340274039800e00e40348085013205540e99213241e01ac304803500e6025c8a0814f240a01b48c740978eba4812042c00700d2484411b81a72432485c0358609006a01cc04291430eba481a042c007029e481c8c9806d867208240058f4d06e901a6034921100da415a034c0990406414a01cc007012e02ac0aa8099000e01a406b80930186034c305803504020444042863504ba002c4588187019a00e42d485bd08fe092c19c80f702d20a34898909f045a0292069c14d0046185c0e792288187001c01d808501a502ae00380ab0126030c069d325029903468ac823722c902966228c7b014a317a061c0d700d2001c30582010222021431a825d001622c40c380390b7a1adc622828b170902ae0038097818a04ec04b8035113203fc053d3590e66041a04dc09b024a049c38b409b83161e2c3c287df0f56072409480c281131ea49ab8780810b01a4a224067816604ec005810d023a13f4033814105ee024200cc91915262b42003c0ab010a001c05383db00324fbca3482d4803302ac00c8007014e0f6c07780e0810b006405580a7000e0f6c076809b010a022401a80d10986191407780d30236038609f942d0051034e07292cd0cdd034605380d0813702ac053800707b6026c0c09273034e497a04dc019015642c40ba9334803305dc070809b0156029c00383db01a6006494540e1800e029c04280ab07b605ea04dc0ab014e001c1ed80e1010a047c0bc86970135047e05394670026503a070c0ab0d3a03bc1b140d38c1e05e2008d32528da083a003c00725ce004400c85a70156034c945932f02f5034e34b800725ce004400c85a701564a3c9978179013749840d9927480331a7434a928c802303b42ed85dd146a00dc0ab801900e6004200cc0730bb602ac01b80ed146a17842ef80a72402497c86c822d03fa0a2cb728c408023029c09e828b09fd001e2d485a7015a001c099877d067600440ca81208023001c0998e8d01da)))) (q (q (ReplayFast.packedGroup 6 0xde04e80318016001c07180010672021c0458073000a048c9bc80410062368c1468581008900c626c850d21c208e48b1402ba4d6433422d924e805300ac014402d81920354025800b040a3abc43789c28057035406485df001605440a9800d006248dc8b5926b005a4d64a2c805713de00aa018c151001a054c06a80c90bbe00dc34c869f006100dea2680c8806345dc01c9174805b002c91b916b25064d64a2c8039243a55640e192848053035406485df210e01f434f8039211d008e0068151029e047419c800b0052008c145828915aa2bac0458013007e1f441d14029801a054401b814f023a002c0398031178e00a4843923722d649ac0719113092a4a14007843d24fe19dc5e8400fa1aa002c21c800124aa0014007845f073e4a0a014c00b00e60474006815100622f1c01b8029005a00042528004805300dc06a80f10052269c83f9459091201943d69090806304740058073067200341d3808b0052269c189811a804700340a880370b02053c09281290016008c04580f101720cca011c037023a01cc0118ff1210e3fcc91b90d522d649ac0719113017a030424a928500760b0c15f91f903ba00c490e81e301f100ee1b0832d064a2574066804c806f03a406f884d20fd008e1c28581023a0ce40058073006e008c1b083ad10024ac478f80b90916123c078923124ea00b4000803b008d00de1c2858106be0eb440092b11e3e02e424580f1246243348b1822d005a51648fb4023804600dc5c3828b188d008e01e8023195e311c2da97271b960404459402392a60d847388022807b35640a48e75193d00de1bb8013053a356454f8d82800b047419c8073001a066c0028b4f17c2369401b827f050a34ac663829d18c1001600684e50256145c00283030e662d4a016c0e3004f004408e86a10022002c006911524e21394245808b00e6006e5f68015851636c2008c00b086210cc074801121aa1a8486b4011801610c4219842d001a0044071801524fe497488a803308b6023c013801b243d009e02c818b04a6026c2cd825b0112203200ac00b086210cc045801100e6005435086972509006ea3181072831005603584330862020430793170a9a008400d4011a4761a8491b400d801a001c8e1400d893e00548d9800d0022024c75385df085600a44d386990f3e51648e6803d00760a5a008c027001a00548d98ea7105e411c0ef91ba801b00548d9800d005a00448dd81df01fa411a008c02d001a005400891b2805b0034013c155238d003622a80152366018401691c7001a411c17491bb0bea009c07190ea804f017403b400d88aa018408a802d238e02b429f8095093e01ec06a941903ea466c02a800d214e1204013807f0f321e74346883703da098c33e854d2399003603d800d02a644aa016c015236603f4823842b2376015c08a80ad08aa018c8e693290d3e472200ac093002a1a7c8e48095093e00b48e680db265100b6049801500d20004823802d00c201d40e18091237501a604983c5093e085403490b1208d01d602b8075002901de24582ac802b005400580770866024e35091c680ef005407490a708b6038c875800b011601cc8dd848b008313ac6d04015a08e00b410a83c5093e031401489a728b2462c3fd85d903de429c06f90eb090e0cd2006c0070c36031482391c302c607d4006919b002a11e434d91c8802b17dc823816301be1e7c87591cf0e5a17249ca88630d1a1d2a006c0c500823d147a4800d002a01dc30b809f022a4d04403811b134e528c1898f05078d0246a0c919a810b002c045862f000e03140a380d480eb115403140718ce20e9a036d03d02290186051809500cd011e104832c8087399440092a90b064acc89a95bb0e320e0486d8d66806f00dc0b582a1008e010c6d282991b59014eaa48da0808f03340cd81451271010e53f835d1c2a160c4759134806f00dc0218da50a16368a021c35d070a3f5449f40379b5229fc7094025829e45aa007c007019600ec009943b001e00949748037032a162201acdb9189e091c6d640258c0a02ec9a880eb0659003e009800f1d52010a007c0070c0a00ec01a8025019602cc0ca874d21e6003ca4a843f0d0a0fc432385a3138e56ac2798e6f0a0d003e00780070672032c009820b008e51c407840478f4a141c9fd971127a250440a0400f800e0654302803b004a0ce406580b3002650ec3a680eb001e0de49a886470416271ca3880f12e22201c89c81410a0d0096009943b026200ec0098339004a0d442f08117208606f40238172804b004ca1d8043000e02ec08d9751004a1a7c8a64043800e181401d8035002650ec05d843901d2044c030403b808600ec039862f01ca01b408d873506ea4552021c04300e2014c19c822080a7010ca1d807100a60ce4949803b0c5e48f439a8075087210ac757908f24e603ec9004075a5220a32038c03b01ea01cc021867500e201d4042822480eb02140488e3d06fa3232038c675027a01bc1b78a8d0aca2952026c28b1805010e01d80f50d1600ec30280e700e2025c215839f00e603d431780070cea0ce410d80750e6a1ccc086809300860cec1ad811901661404053812304da02e4052828d2522013447d8387095a194c5bd40a5a79202940b7816d0b020e146dc40a58f864ac43db88011cca272a049c00700ea043439987350c0a) (q (ReplayFast.packedGroup 5 0x1600c8073003a01bc008864d00160374002401d80160184009801900e6001c065801f188e36ec00e87b52552006403983390345007e28b801900e60ce400f850d1669007e00380cb00260064039800b0a1a36fc6e18c450ee209f42aa8cad1aae22a41438bc4801b0514038800c8037001c06540198016037400d801900221934087855f290a1edc401836106721f443f18e6516f5006e04a801b0672001c03380b08037143400cc01906c20ce47ea828c8033006404a8073000e019c00d80130141006e04a800700ce390a00cc339051a0e1400f8010801f0a24007401586420212008c00b000e01b406380e90016001c014842b0101003e19c8aef295e2bc2002c5bb0fa1000600280070002421a002c01102a201ec002800701aa032408685df0672005416d801900a20bc417b82ed009e211c05a809f00365564743800e8037150c00380d5040a15ec016400f800e003c40b921a80330b6c03d8007025a51648fc955903de205c00791c105ea464a00ac00700f6035406485df002205440028015023a04b4a2c804923f2556405a81ef102e027c8e080ad0e661c7200ac0070672002c0a293d100c2270a007c057001e002a008c07b000e03240038151233e001ca26808c801f52ac9ff4005800e49aa000c0070016022c041833901d2038c01b8011086610e4002800121aa49ac92a9237011e01740199359001e487453d8143028a062c30080f305b60572000c00b002210e40038339000a0004219803701d2022c0398015091601044d8800f028a0bc417b80cf0d32006c28684e3051a01e47144015801600442198439000e03a4927802b0061003e003810d00e6019c1a1804f0e660caa002c00b002200040038433087200dc074808b00e6003408e800f000a00ac24584e50035003e003800b002210cc08e800d087200dc0748339011601cc00790d524aa06e494280330046095c00a8018802300dc00380e90016022c013927f21aa00bc0068011246e016421e926b037217d41278819266e3a448fc8677004900be003802724fe00dc005808726f245ac0179237085a092492a921d10161f5c75c402f800e009c93f926b001603a486a808726f245ac0178037011e038c91b8051243a29ec0f5810901f1009e01b800701c603a4005808b004e1a8486b808f007649c402e848b2476014401c921f0476094ca17403b800e002c04380e3004e4de4350917101d2435c0178037011e10b492e845b09b248ec1308249102a487c0c5805b02121e3201bc0e3006e00ec88a4037800e03a407190972226002c21984392216116c01b403b800e038c3509112807317bc30094a1243d) (ReplayFast.packedGroup 4 0x140398da51b62372c12382b300be311a006c07306720084066800c801f000c00280731b860acc6d1400b80060e141b0800500161d1445f86d711f620040c680d88017001c00580cb00060e1400288fb1c1a000c1c288fb00163a544578007019631e469f81050506338a005c003070a0d8447d80110016003a008c00306c2399440092a9070a001447d8011002a56ec6fd4015800a383a008c01300060e1447d867b1d2a31ea007c003000a01cc0218e1e801719ec727400386720a34002810f00e6000c59888d7002201ba001c339051a0014a4287b71006005414588e3001e002c56d8b2d11f6000c106400b8672002c1468005290a1efc44a83611e0e246c5a9400f8672002c00a800f05190056003801301960ce414694850f6e200c00b846080170ce4146800b00320054009850d016d006619c828d290a1efc44a828b003d005619c800516aa0a24578828b00322b6c00a8b1a80170ce41468005290a1efc44a87b71006002c00383a90516238c00f801d15b62cb4045831b0be5007e19c828d000a242c7608acf002a2c3a00ec33905122bc200cc005067222bc16b820d0516000c56d401180261e42002c073067200640028b35003201cc00e806f122e0042002c01900e60074037836f0aca004432680050ece1f4452a810f0ee1))) (q (ReplayFast.packedGroup 3 0x3e001800500e636846dc856307260acca61973500de36d40728d0e801b002c0028073003601bc0068da1105236ba006c00b00e6001c00d800d048e004c2868c44801b01cc03780051b4600343f040078022003c005800500e6001c6d2802101962a22008c00f001601cc0038011048e004c62380210196312c03794af1889004e00188ed00e6004c0378005001a1f8446b8cad020a1de2008c00f001601cc0038db10042032c545400f8016000c0028073000e00440338551032a01bc1b7800f29021ed4954801500a636b200ac36f29021efc44a87bb104e000c03982b30ca61d6c6dc885b0b02134c2b040118006) (q (ReplayFast.packedGroup 1 0x340078005000604ac270807311da1124252800107ca506424c80b9002200d465a821b04e2002433a837f01310046252800107ca000c1c986790131) (ReplayFast.packedGroup 0 0xd000a000c003812b001601cc0078001078636b2000c00b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38883 : (runProg 6 (evenMask 217) (s38883,get4 s38883 0) p38883).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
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
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h28 h44 h56 h64 h72 h76 h80 h88 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s38883 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3614,Z6666,(R u1 Z4 1)⟩,⟨Z1025,Z4542,(R (R Z7560 u64 64) u128 128),Z1025⟩,⟨Z1819,Z5406,Z1819,Z1819⟩,⟨(R u49 Z2591 49),(R Z5793 u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z173 72),Z3857,Z6857,(R u72 Z173 72)⟩,⟨(R u56 (R u24 Z1208 24) 56),(R Z4654 u106 106),Z7808,(R u56 (R u24 Z1208 24) 56)⟩,⟨Z1974,Z5497,Z1974,Z1974⟩,⟨Z2828,Z5998,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z446 65),Z4257,(R (R (R Z7127 u28 28) u64 64) u128 128),(R u65 Z446 65)⟩,⟨Z1404,Z5230,Z1404,Z1404⟩,⟨(R Z2238 u108 108),(R Z5591 u106 106),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3031,Z6178,Z3031,Z3031⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z4390 u103 103),Z7311,(R u80 (R u72 Z812 72) 80)⟩,⟨(R u29 Z1554 29),Z5318,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2397 45),Z5695,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3317,Z6438,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3651,(R (R Z6706 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u93 Z1082 93),Z4566,(R (R Z7626 u64 64) u128 128),(R u93 Z1082 93)⟩,⟨(R u44 Z1835 44),Z5434,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u56 Z2647 56),(R (R Z5817 u103 103) u106 106),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u14 Z256 14),Z3885,Z6918,(R u14 Z256 14)⟩,⟨Z1307,Z4687,Z1307,Z1307⟩,⟨Z2031,Z5527,Z2031,Z2031⟩,⟨(R u56 (R u24 Z2859 24) 56),Z6035,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4292,Z7178,(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨Z1454,Z5248,Z1454,Z1454⟩,⟨(R u44 (R u12 Z2258 12) 44),Z5611,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z3050,Z6226,Z3050,Z3050⟩⟩,⟨⟨Z907,Z4430,(R Z7347 u28 28),Z907⟩,⟨(R u93 Z1592 93),Z5338,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2497 49),(R Z5717 u103 103),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3359,(R (R (R Z6532 u28 28) u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,Z6769,(R u65 Z66 65)⟩,⟨(R Z1143 u88 88),(R Z4595 u106 106),(R (R (R Z7731 u28 28) u64 64) u128 128),(R Z1143 u88 88)⟩,⟨Z1867,Z5455,Z1867,Z1867⟩,⟨(R u113 Z2708 113),(R Z5840 u106 106),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z320,Z4207,(R Z6987 u28 28),Z320⟩,⟨Z1346,Z4732,Z1346,Z1346⟩,⟨Z2083,Z5550,Z2083,Z2083⟩,⟨Z2963,Z6086,Z2963,Z2963⟩⟩,⟨⟨(R Z559 u76 76),Z4329,Z7217,(R Z559 u76 76)⟩,⟨(R u93 Z1487 93),Z5271,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2320 109),(R Z5637 u106 106),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3104 u108 108) u128 128),Z6286,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨Z941,Z4466,Z7375,Z941⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5364,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2519 113),(R Z5736 u106 106),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3460,(R (R Z6568 u64 64) u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3786,(R Z6834 u28 28),(R u1 Z103 1)⟩,⟨Z1186,(R (R Z4624 u103 103) u106 106),(R (R Z7765 u64 64) u128 128),Z1186⟩,⟨Z1945,Z5475,Z1945,Z1945⟩,⟨Z2777,Z5868,Z2777,Z2777⟩⟩,⟨⟨(R u72 Z383 72),Z4230,(R (R Z7052 u64 64) u128 128),(R u72 Z383 72)⟩,⟨(R Z1381 u28 28),Z5210,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2189,(R Z5569 u106 106),Z2189,Z2189⟩,⟨Z2999,Z6134,Z2999,Z2999⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4352,Z7259,(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5293 u106 106),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2337 45),Z5666,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3207 u128 128),Z6394,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z989,Z4510,(R Z7517 u28 28),Z989⟩,⟨(R Z1762 u106 106),Z5384,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2552 113),(R Z5767 u103 103),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3506,Z6611,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,Z6674,(R u65 Z20 65)⟩,⟨Z1035,Z4550,(R Z7582 u28 28),Z1035⟩,⟨(R u44 Z1823 44),Z5411,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2604 113),(R Z5797 u106 106),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z183,Z3873,Z6869,Z183⟩,⟨(R u56 (R u24 Z1216 24) 56),(R Z4663 u106 106),Z7833,(R u56 (R u24 Z1216 24) 56)⟩,⟨Z1983,Z5506,Z1983,Z1983⟩,⟨(R (R Z2836 u103 103) u120 120),Z6010,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4264,Z7132,(R u14 (R u12 Z460 12) 14)⟩,⟨Z1409,Z5235,Z1409,Z1409⟩,⟨(R u44 Z2243 44),Z5596,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3035,Z6196,Z3035,Z3035⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4402,Z7318,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1564 29),Z5322,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2412 109),Z5700,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3321,(R Z6494 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3677,Z6723,(R u1 Z37 1)⟩,⟨Z1095,Z4578,(R Z7691 u28 28),Z1095⟩,⟨Z1845,Z5438,Z1845,Z1845⟩,⟨Z2668,(R (R Z5822 u103 103) u106 106),Z2668,Z2668⟩⟩,⟨⟨(R Z270 u8 8),Z4190,Z6946,(R Z270 u8 8)⟩,⟨(R Z1328 u28 28),Z4699,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u56 Z2036 56),Z5532,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u113 Z2921 113),Z6048,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z518 12),Z4302,Z7184,(R u12 Z518 12)⟩,⟨(R Z1463 u76 76),Z5252,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u45 Z2297 45),(R Z5618 u106 106),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u44 Z3055 44),Z6242,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z922,(R Z4442 u106 106),(R (R (R Z7352 u28 28) u64 64) u128 128),Z922⟩,⟨Z1604,(R Z5345 u106 106),Z1604,Z1604⟩,⟨(R u113 Z2507 113),Z5722,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3382,Z6540,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3739,(R Z6795 u28 28),(R u65 Z70 65)⟩,⟨(R Z1147 u88 88),Z4602,Z7736,(R Z1147 u88 88)⟩,⟨(R u45 Z1873 45),Z5459,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2720 113),(R Z5845 u106 106),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z324 u8 8),Z4214,(R (R Z7000 u64 64) u128 128),(R Z324 u8 8)⟩,⟨Z1350,Z5196,Z1350,Z1350⟩,⟨(R u109 Z2122 109),Z5554,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2976,Z6094,Z2976,Z2976⟩⟩,⟨⟨(R Z563 u76 76),Z4334,(R Z7238 u28 28),(R Z563 u76 76)⟩,⟨(R u93 Z1491 93),Z5276,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2324 109),Z5644,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z6292 u64 64) u128 128),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z962,Z4476,(R (R Z7391 u64 64) u128 128),Z962⟩,⟨Z1733,Z5368,Z1733,Z1733⟩,⟨(R u49 Z2524 49),Z5741,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3465,Z6580,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3803,Z6840,(R u65 Z117 65)⟩,⟨Z1192,(R Z4631 u103 103),Z7773,Z1192⟩,⟨Z1956,(R Z5482 u103 103),Z1956,Z1956⟩,⟨(R Z2781 u120 120),Z5954,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4236,Z7064,(R u80 (R u72 Z390 72) 80)⟩,⟨(R Z1385 u28 28),(R Z5215 u106 106),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2203,Z5574,Z2203,Z2203⟩,⟨Z3009,Z6146,Z3009,Z3009⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4364,Z7269,(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1507 29),Z5298,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2358 109),Z5674,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3232 u64 64),(R Z6408 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u24 Z995 24),Z4516,Z7529,(R u24 Z995 24)⟩,⟨Z1787,Z5389,Z1787,Z1787⟩,⟨(R u113 Z2556 113),(R Z5772 u106 106),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3564,Z6618,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,(R (R Z6686 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R Z1040 u88 88),Z4555,Z7589,(R Z1040 u88 88)⟩,⟨(R u44 Z1827 44),(R Z5423 u103 103),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2614 113),Z5802,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3877,(R (R Z6880 u64 64) u128 128),(R u1 Z200 1)⟩,⟨(R u29 Z1255 29),(R Z4668 u106 106),(R (R Z7847 u64 64) u128 128),(R u29 Z1255 29)⟩,⟨Z1993,(R Z5514 u106 106),Z1993,Z1993⟩,⟨(R u56 Z2841 56),Z6018,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u12 Z475 12),Z4274,Z7146,(R u12 Z475 12)⟩,⟨Z1440,(R Z5239 u103 103),Z1440,Z1440⟩,⟨(R u44 Z2248 44),(R Z5601 u106 106),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3042,Z6203,Z3042,Z3042⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4414,Z7323,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1568 29),Z5329,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2435,Z5708,Z2435,Z2435⟩,⟨Z3335,(R Z6504 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3684,(R Z6753 u28 28),(R u1 Z41 1)⟩,⟨(R u24 Z1111 24),Z4584,(R (R (R Z7704 u28 28) u64 64) u128 128),(R u24 Z1111 24)⟩,⟨Z1851,Z5443,Z1851,Z1851⟩,⟨(R Z2675 u120 120),(R Z5827 u103 103),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u72 Z286 72),Z4196,Z6953,(R u72 Z286 72)⟩,⟨Z1335,Z4704,Z1335,Z1335⟩,⟨(R u56 Z2044 56),Z5537,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2942,(R Z6060 u28 28),Z2942,Z2942⟩⟩,⟨⟨Z531,Z4310,Z7205,Z531⟩,⟨(R u29 Z1469 29),Z5259,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z5625 u103 103) u106 106),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3082,Z6256,Z3082,Z3082⟩⟩,⟨⟨Z927,Z4448,Z7358,Z927⟩,⟨(R u80 Z1644 80),Z5350,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2511 113),(R Z5726 u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3433,Z6554,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3759,(R Z6807 u28 28),(R u1 Z89 1)⟩,⟨(R u24 Z1153 24),Z4614,Z7742,(R u24 Z1153 24)⟩,⟨(R u109 Z1917 109),Z5464,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2746 56),Z5854,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R u72 Z331 72),Z4219,Z7011,(R u72 Z331 72)⟩,⟨Z1355,(R Z5200 u103 103),Z1355,Z1355⟩,⟨(R u44 Z2140 44),(R (R Z5559 u103 103) u106 106),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2987,Z6102,Z2987,Z2987⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R Z4340 u103 103),(R Z7244 u28 28),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u93 Z1495 93),Z5280,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2329,Z5652,Z2329,Z2329⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6362,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z971,Z4490,(R Z7490 u28 28),Z971⟩,⟨Z1737,(R Z5375 u106 106),Z1737,Z1737⟩,⟨(R u49 Z2528 49),Z5746,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3491,Z6588,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3829,Z6845,(R u65 Z127 65)⟩,⟨(R Z1197 u88 88),(R Z4642 u103 103),(R (R Z7786 u64 64) u128 128),(R Z1197 u88 88)⟩,⟨Z1963,(R Z5487 u103 103),Z1963,Z1963⟩,⟨Z2785,Z5978,Z2785,Z2785⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4246,Z7085,(R (R u72 Z402 72) u88 88)⟩,⟨Z1392,Z5220,Z1392,Z1392⟩,⟨Z2229,Z5579,Z2229,Z2229⟩,⟨Z3018,Z6156,Z3018,Z3018⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4374,(R (R Z7282 u64 64) u128 128),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1527 93),Z5304,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2383 45),(R Z5681 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3237,Z6418,Z3237,Z3237⟩⟩,⟨⟨(R u24 Z1002 24),(R Z4526 u106 106),Z7535,(R u24 Z1002 24)⟩,⟨Z1800,(R Z5394 u103 103),Z1800,Z1800⟩,⟨(R u49 Z2576 49),Z5777,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3574,(R (R Z6626 u64 64) u128 128),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3644,Z6694,(R u65 Z28 65)⟩,⟨Z1065,(R Z4559 u103 103),Z7606,Z1065⟩,⟨Z1831,Z5429,Z1831,Z1831⟩,⟨Z2626,Z5809,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z232 65),Z3881,Z6901,(R u65 Z232 65)⟩,⟨(R u93 Z1292 93),Z4675,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1999,Z5523,Z1999,Z1999⟩,⟨(R u56 (R u24 Z2850 24) 56),(R (R Z6028 u64 64) u128 128),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z4281 u103 103),(R (R Z7169 u64 64) u128 128),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1446,Z5244,Z1446,Z1446⟩,⟨(R u44 Z2253 44),Z5606,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3046,Z6216,Z3046,Z3046⟩⟩,⟨⟨Z883,Z4420,Z7330,Z883⟩,⟨(R u93 Z1582 93),(R Z5333 u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z5712,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3351,(R Z6518 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3706,Z6758,(R u65 Z62 65)⟩,⟨Z1139,(R Z4590 u103 103),(R Z7718 u28 28),Z1139⟩,⟨Z1860,Z5451,Z1860,Z1860⟩,⟨(R Z2679 u120 120),(R Z5835 u103 103),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z300,Z4202,Z6957,Z300⟩,⟨Z1342,Z4722,Z1342,Z1342⟩,⟨(R u72 Z2069 72),(R Z5543 u103 103),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2953,Z6070,Z2953,Z2953⟩⟩,⟨⟨Z555,Z4322,Z7212,Z555⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5263,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2316 109),(R Z5630 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3100 u128 128),Z6270,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z932,Z4452,Z7366,Z932⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5356 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2515 113),(R Z5731 u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3454,Z6562,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3765,(R (R Z6817 u64 64) u128 128),(R u1 Z99 1)⟩,⟨Z1160,Z4619,Z7755,Z1160⟩,⟨Z1936,Z5471,Z1936,Z1936⟩,⟨Z2754,Z5861,Z2754,Z2754⟩⟩,⟨⟨Z343,(R Z4224 u103 103),(R (R Z7030 u64 64) u128 128),Z343⟩,⟨Z1359,Z5205,Z1359,Z1359⟩,⟨(R u44 Z2151 44),(R Z5564 u103 103),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z2995 u106 106),Z6120,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4348,Z7249,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1499 93),(R Z5286 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5657,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3182 u64 64),Z6378,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z984,Z4496,(R (R Z7500 u64 64) u128 128),Z984⟩,⟨Z1757,Z5380,Z1757,Z1757⟩,⟨(R u49 Z2532 49),Z5756,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3500,(R (R Z6600 u64 64) u128 128),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z139,Z3849,Z6850,Z139⟩,⟨(R u24 Z1202 24),(R Z4648 u103 103),Z7803,(R u24 Z1202 24)⟩,⟨Z1969,(R Z5492 u106 106),Z1969,Z1969⟩,⟨(R u56 Z2795 56),Z5990,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u1 Z415 1),Z4251,Z7092,(R u1 Z415 1)⟩,⟨Z1400,Z5226,Z1400,Z1400⟩,⟨Z2234,Z5586,Z2234,Z2234⟩,⟨Z3026,(R (R Z6166 u64 64) u128 128),Z3026,Z3026⟩⟩,⟨⟨(R u80 Z756 80),Z4383,(R (R Z7291 u64 64) u128 128),(R u80 Z756 80)⟩,⟨(R u93 Z1533 93),Z5311,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2393 45),(R Z5688 u106 106),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3259 u128 128),Z6430,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z1018,Z4532,(R (R Z7545 u64 64) u128 128),Z1018⟩,⟨(R Z1814 u103 103),(R Z5398 u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2587 49),Z5788,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3591,Z6658,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3615,Z6668,(R u1 Z8 1)⟩,⟨Z1029,Z4546,(R (R Z7563 u64 64) u128 128),Z1029⟩,⟨(R u44 Z1820 44),Z5407,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2600,(R Z5794 u103 103),Z2600,Z2600⟩⟩,⟨⟨(R u72 Z174 72),Z3861,Z6858,(R u72 Z174 72)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R Z4655 u106 106),(R (R Z7811 u64 64) u128 128),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z1975,Z5500,Z1975,Z1975⟩,⟨Z2831,Z6000,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z447 65),Z4258,Z7128,(R u65 Z447 65)⟩,⟨Z1406,Z5232,Z1406,Z1406⟩,⟨(R Z2239 u108 108),Z5592,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3032,Z6182,Z3032,Z3032⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4392 u103 103),Z7314,(R u80 (R u72 Z823 72) 80)⟩,⟨(R u29 Z1555 29),(R Z5319 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2398 45),Z5696,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3318,Z6442,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3671,(R (R Z6708 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u93 Z1083 93),Z4568,(R (R Z7629 u64 64) u128 128),(R u93 Z1083 93)⟩,⟨(R u44 Z1836 44),(R Z5435 u103 103),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2652,(R (R Z5818 u103 103) u106 106),Z2652,Z2652⟩⟩,⟨⟨(R u14 Z264 14),Z3886,(R Z6921 u28 28),(R u14 Z264 14)⟩,⟨Z1316,Z4690,Z1316,Z1316⟩,⟨Z2032,Z5529,Z2032,Z2032⟩,⟨(R (R u56 Z2861 56) u64 64),Z6036,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z512,Z4293,Z7179,Z512⟩,⟨Z1457,Z5249,Z1457,Z1457⟩,⟨(R u44 (R u12 Z2260 12) 44),Z5612,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z3051,Z6228,Z3051,Z3051⟩⟩,⟨⟨Z908,Z4432,(R Z7348 u28 28),Z908⟩,⟨(R u93 Z1593 93),Z5339,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2498 49),(R Z5718 u106 106),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3372,Z6534,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,Z6770,(R u65 Z67 65)⟩,⟨(R Z1144 u88 88),(R Z4596 u106 106),(R (R (R Z7732 u28 28) u64 64) u128 128),(R Z1144 u88 88)⟩,⟨(R Z1868 u108 108),(R Z5456 u103 103),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2713 113),(R Z5841 u106 106),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z321 u8 8),Z4210,(R (R (R Z6991 u28 28) u64 64) u128 128),(R Z321 u8 8)⟩,⟨Z1347,Z5193,Z1347,Z1347⟩,⟨(R u45 Z2084 45),(R Z5551 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2965,Z6088,Z2965,Z2965⟩⟩,⟨⟨(R Z560 u76 76),Z4330,Z7219,(R Z560 u76 76)⟩,⟨(R u93 Z1488 93),Z5272,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2321 109),Z5638,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3105,Z6288,Z3105,Z3105⟩⟩,⟨⟨Z957,Z4468,(R (R Z7376 u64 64) u128 128),Z957⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5365 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2521 113),(R Z5737 u106 106),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3462,Z6570,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3793,(R Z6835 u28 28),(R u1 Z104 1)⟩,⟨Z1187,(R Z4626 u103 103),(R (R Z7768 u64 64) u128 128),Z1187⟩,⟨Z1946,Z5476,Z1946,Z1946⟩,⟨Z2778,Z5899,Z2778,Z2778⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4232,Z7054,(R u80 (R u72 Z384 72) 80)⟩,⟨(R Z1382 u28 28),Z5211,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u44 Z2197 44),(R Z5570 u106 106),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3000,Z6136,Z3000,Z3000⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4358,(R (R Z7264 u64 64) u128 128),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1504 29),(R Z5295 u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5667,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R Z3208 u128 128),(R (R Z6398 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u24 Z990 24),Z4512,(R (R (R Z7521 u28 28) u64 64) u128 128),(R u24 Z990 24)⟩,⟨(R Z1763 u106 106),Z5385,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2553 113),(R Z5768 u106 106),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3517,Z6612,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,Z6676,(R u65 Z21 65)⟩,⟨(R Z1036 u88 88),Z4551,(R Z7583 u28 28),(R Z1036 u88 88)⟩,⟨Z1824,Z5415,Z1824,Z1824⟩,⟨(R u113 Z2605 113),(R Z5799 u106 106),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z186 72),Z3874,Z6870,(R u72 Z186 72)⟩,⟨(R u56 (R u24 Z1219 24) 56),(R Z4664 u106 106),(R (R Z7836 u64 64) u128 128),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z1984,Z5507,Z1984,Z1984⟩,⟨(R (R Z2837 u103 103) u120 120),Z6012,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u14 Z466 14),Z4266,(R (R Z7136 u64 64) u128 128),(R u14 Z466 14)⟩,⟨Z1410,Z5236,Z1410,Z1410⟩,⟨(R u44 Z2245 44),Z5597,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3037,Z6198,Z3037,Z3037⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4403,(R (R Z7319 u64 64) u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1565 29),Z5325,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2420 109),Z5701,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3325,(R Z6498 u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3679,Z6738,(R u1 Z38 1)⟩,⟨(R u24 Z1096 24),Z4580,(R Z7692 u28 28),(R u24 Z1096 24)⟩,⟨Z1847,Z5440,Z1847,Z1847⟩,⟨Z2669,(R Z5823 u103 103),Z2669,Z2669⟩⟩,⟨⟨(R u72 Z276 72),Z4192,(R Z6948 u28 28),(R u72 Z276 72)⟩,⟨(R Z1329 u28 28),Z4700,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u56 Z2038 56),(R Z5534 u103 103),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u113 Z2927 113),Z6050,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z519 12),Z4306,(R (R Z7187 u64 64) u128 128),(R u12 Z519 12)⟩,⟨(R Z1464 u76 76),Z5253,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u45 Z2299 45),Z5619,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u44 Z3060 44),(R Z6250 u28 28),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨Z923,(R Z4443 u106 106),Z7353,Z923⟩,⟨Z1606,Z5346,Z1606,Z1606⟩,⟨(R u113 Z2508 113),Z5723,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3384,Z6546,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3741,Z6796,(R u65 Z71 65)⟩,⟨Z1148,Z4603,Z7737,Z1148⟩,⟨(R u45 Z1879 45),Z5461,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2731,(R Z5846 u106 106),Z2731,Z2731⟩⟩,⟨⟨(R Z325 u8 8),Z4215,Z7001,(R Z325 u8 8)⟩,⟨Z1351,Z5197,Z1351,Z1351⟩,⟨(R Z2133 u106 106),Z5556,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2979,Z6096,Z2979,Z2979⟩⟩,⟨⟨Z564,Z4336,(R Z7239 u28 28),Z564⟩,⟨(R u93 Z1492 93),(R Z5277 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2325 109),Z5645,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6350,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z967,Z4478,Z7392,Z967⟩,⟨Z1734,Z5371,Z1734,Z1734⟩,⟨(R u49 Z2525 49),Z5742,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3467,Z6582,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3823,Z6842,(R u65 Z118 65)⟩,⟨Z1193,(R Z4632 u103 103),(R (R Z7775 u64 64) u128 128),Z1193⟩,⟨Z1957,(R Z5483 u103 103),Z1957,Z1957⟩,⟨(R Z2782 u120 120),Z5962,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u72 Z392 72),Z4242,(R (R Z7067 u64 64) u128 128),(R u72 Z392 72)⟩,⟨Z1388,Z5216,Z1388,Z1388⟩,⟨Z2205,Z5575,Z2205,Z2205⟩,⟨Z3011,Z6150,Z3011,Z3011⟩⟩,⟨⟨Z724,Z4366,(R (R Z7271 u64 64) u128 128),Z724⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5300,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2363 109),Z5675,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3233 u64 64),Z6410,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u24 Z996 24),Z4518,(R (R Z7530 u64 64) u128 128),(R u24 Z996 24)⟩,⟨Z1788,(R (R Z5390 u103 103) u106 106),Z1788,Z1788⟩,⟨(R u113 Z2557 113),(R Z5773 u106 106),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3566,Z6620,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,(R (R Z6688 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R Z1041 u88 88),Z4556,Z7591,(R Z1041 u88 88)⟩,⟨Z1828,(R Z5424 u106 106),Z1828,Z1828⟩,⟨(R u113 Z2615 113),Z5804,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3878,(R (R Z6882 u64 64) u128 128),(R u65 Z221 65)⟩,⟨(R u93 Z1281 93),(R Z4670 u106 106),(R (R Z7848 u64 64) u128 128),(R u93 Z1281 93)⟩,⟨Z1995,Z5515,Z1995,Z1995⟩,⟨(R u56 Z2843 56),Z6020,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u14 Z476 14),Z4277,(R (R Z7151 u64 64) u128 128),(R u14 Z476 14)⟩,⟨Z1441,(R Z5240 u106 106),Z1441,Z1441⟩,⟨(R u44 (R u12 Z2249 12) 44),Z5602,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3043,Z6204,Z3043,Z3043⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4415,Z7324,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1569 29),Z5330,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5709 u103 103),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3337,(R Z6510 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3688,Z6754,(R u1 Z42 1)⟩,⟨Z1114,Z4586,(R Z7706 u28 28),Z1114⟩,⟨Z1854,(R Z5446 u103 103),Z1854,Z1854⟩,⟨(R Z2676 u120 120),(R Z5829 u103 103),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u72 Z289 72),Z4198,Z6954,(R u72 Z289 72)⟩,⟨Z1336,Z4706,Z1336,Z1336⟩,⟨(R u56 Z2047 56),Z5540,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2946,Z6062,Z2946,Z2946⟩⟩,⟨⟨Z550,Z4314,Z7206,Z550⟩,⟨(R u29 Z1473 29),(R Z5260 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2313 109),(R Z5626 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3087,Z6258,Z3087,Z3087⟩⟩,⟨⟨Z928,Z4449,(R (R Z7361 u64 64) u128 128),Z928⟩,⟨(R (R Z1654 u88 88) u128 128),Z5351,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2512 113),(R Z5727 u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3434,Z6556,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3762,Z6808,(R u1 Z90 1)⟩,⟨(R u24 Z1154 24),Z4615,Z7745,(R u24 Z1154 24)⟩,⟨(R Z1920 u103 103),(R Z5465 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 Z2748 56),Z5855,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u72 Z332 72),Z4220,Z7012,(R u72 Z332 72)⟩,⟨Z1356,(R Z5201 u106 106),Z1356,Z1356⟩,⟨Z2144,(R Z5560 u103 103),Z2144,Z2144⟩,⟨Z2990,Z6106,Z2990,Z2990⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R Z4342 u106 106),(R Z7246 u28 28),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u93 Z1496 93),Z5282,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2330 45),Z5653,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6366,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z979,Z4492,Z7491,Z979⟩,⟨Z1750,Z5376,Z1750,Z1750⟩,⟨(R u49 Z2529 49),Z5750,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3495,Z6592,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,Z6846,(R u65 Z128 65)⟩,⟨(R Z1198 u88 88),(R Z4643 u103 103),(R (R Z7790 u64 64) u128 128),(R Z1198 u88 88)⟩,⟨Z1966,(R Z5488 u106 106),Z1966,Z1966⟩,⟨(R Z2786 u120 120),Z5980,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z406,Z4247,Z7086,Z406⟩,⟨Z1394,Z5221,Z1394,Z1394⟩,⟨Z2230,Z5580,Z2230,Z2230⟩,⟨Z3022,Z6158,Z3022,Z3022⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4378,Z7284,(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1528 93),Z5305,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2384 45),(R Z5682 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3254,Z6420,Z3254,Z3254⟩⟩,⟨⟨Z1005,(R Z4527 u106 106),Z7536,Z1005⟩,⟨Z1811,(R Z5395 u103 103),Z1811,Z1811⟩,⟨(R u49 Z2577 49),Z5780,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3575,(R (R Z6628 u64 64) u128 128),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3645,Z6696,(R u65 Z29 65)⟩,⟨(R u93 Z1070 93),(R Z4560 u103 103),Z7610,(R u93 Z1070 93)⟩,⟨(R u44 Z1832 44),Z5431,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2628,Z5810,Z2628,Z2628⟩⟩,⟨⟨Z244,Z3882,Z6903,Z244⟩,⟨(R u93 Z1293 93),Z4676,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2001,(R Z5524 u103 103),Z2001,Z2001⟩,⟨(R u56 Z2852 56),Z6030,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R Z4284 u103 103),Z7174,(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨Z1448,Z5245,Z1448,Z1448⟩,⟨(R u44 Z2254 44),Z5607,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3047,Z6218,Z3047,Z3047⟩⟩,⟨⟨Z894,Z4422,(R (R Z7331 u64 64) u128 128),Z894⟩,⟨(R u93 Z1583 93),Z5334,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2490 49),Z5714,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3352,(R Z6520 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3708,(R (R Z6763 u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z1140,(R Z4591 u103 103),(R (R (R Z7722 u28 28) u64 64) u128 128),Z1140⟩,⟨Z1863,Z5452,Z1863,Z1863⟩,⟨(R Z2680 u120 120),(R Z5836 u103 103),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z314,Z4203,(R (R Z6958 u64 64) u128 128),Z314⟩,⟨Z1343,Z4726,Z1343,Z1343⟩,⟨(R u72 Z2071 72),(R Z5544 u106 106),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2958,Z6078,Z2958,Z2958⟩⟩,⟨⟨Z556,Z4323,Z7213,Z556⟩,⟨(R u93 Z1484 93),Z5266,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2317 109),(R Z5631 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3101 u108 108) u128 128),Z6278,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z933,Z4458,(R (R Z7369 u64 64) u128 128),Z933⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5357,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2516 113),(R Z5732 u106 106),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3455,Z6564,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3767,(R Z6829 u28 28),(R u1 Z100 1)⟩,⟨Z1161,Z4620,Z7757,Z1161⟩,⟨Z1937,Z5472,Z1937,Z1937⟩,⟨Z2768,Z5862,Z2768,Z2768⟩⟩,⟨⟨(R Z352 u103 103),(R Z4226 u106 106),Z7039,(R Z352 u103 103)⟩,⟨Z1360,Z5206,Z1360,Z1360⟩,⟨(R u44 Z2152 44),(R Z5565 u103 103),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z2996 u106 106),(R Z6126 u28 28),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4349,Z7251,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1500,(R Z5287 u103 103),Z1500,Z1500⟩,⟨(R u45 Z2334 45),Z5658,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3183,Z6382,Z3183,Z3183⟩⟩,⟨⟨Z985,Z4502,(R Z7512 u28 28),Z985⟩,⟨(R Z1759 u106 106),Z5381,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2549 113),Z5759,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3501,Z6606,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z141,Z3850,Z6851,Z141⟩,⟨(R u24 Z1203 24),(R Z4650 u106 106),Z7804,(R u24 Z1203 24)⟩,⟨Z1971,(R Z5493 u106 106),Z1971,Z1971⟩,⟨(R u56 Z2796 56),Z5992,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4252,Z7093,(R u65 Z434 65)⟩,⟨Z1401,(R Z5227 u103 103),Z1401,Z1401⟩,⟨Z2235,Z5587,Z2235,Z2235⟩,⟨Z3028,(R (R Z6168 u64 64) u128 128),Z3028,Z3028⟩⟩,⟨⟨(R u80 Z758 80),Z4384,Z7307,(R u80 Z758 80)⟩,⟨(R u93 Z1535 93),Z5312,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2394 45),(R Z5690 u106 106),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3260 u128 128),Z6432,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z1019,Z4534,Z7553,Z1019⟩,⟨Z1815,(R Z5400 u106 106),Z1815,Z1815⟩,⟨(R u49 Z2588 49),(R (R Z5789 u103 103) u106 106),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3595,Z6660,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3616,(R (R Z6670 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1030,Z4547,(R Z7578 u28 28),Z1030⟩,⟨Z1821,Z5409,Z1821,Z1821⟩,⟨(R u113 Z2602 113),(R Z5795 u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z179 72),Z3866,Z6860,(R u72 Z179 72)⟩,⟨(R u24 Z1212 24),(R Z4656 u106 106),(R (R Z7814 u64 64) u128 128),(R u24 Z1212 24)⟩,⟨Z1976,Z5501,Z1976,Z1976⟩,⟨(R (R Z2834 u103 103) u120 120),Z6006,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z455,Z4260,Z7129,Z455⟩,⟨Z1407,Z5233,Z1407,Z1407⟩,⟨(R Z2240 u108 108),Z5593,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3033,(R Z6190 u28 28),Z3033,Z3033⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R Z4394 u106 106),Z7315,(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u29 Z1556 29),(R Z5320 u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2409 109),Z5697,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3319,(R (R Z6446 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z35,Z3672,(R (R Z6710 u64 64) u128 128),Z35⟩,⟨(R u93 Z1088 93),Z4569,(R Z7688 u28 28),(R u93 Z1088 93)⟩,⟨Z1837,(R Z5436 u106 106),Z1837,Z1837⟩,⟨Z2662,(R (R Z5820 u103 103) u106 106),Z2662,Z2662⟩⟩,⟨⟨(R u14 Z265 14),(R Z3942 u103 103),Z6926,(R u14 Z265 14)⟩,⟨Z1317,Z4691,Z1317,Z1317⟩,⟨(R u56 Z2033 56),Z5530,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u49 Z2895 49),Z6038,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z513 12),Z4294,Z7180,(R u12 Z513 12)⟩,⟨(R Z1460 u76 76),(R Z5250 u103 103),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u44 (R u12 Z2261 12) 44),Z5615,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3052,(R (R Z6232 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z920,Z4434,(R Z7349 u28 28),Z920⟩,⟨(R u93 Z1594 93),Z5341,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2505 49),Z5719,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3373,Z6536,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3737,Z6771,(R u65 Z68 65)⟩,⟨(R Z1145 u88 88),Z4599,Z7733,(R Z1145 u88 88)⟩,⟨(R Z1869 u108 108),(R Z5457 u106 106),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2714 113),(R Z5842 u106 106),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z322 u8 8),Z4211,Z6993,(R Z322 u8 8)⟩,⟨Z1348,Z5194,Z1348,Z1348⟩,⟨Z2107,(R Z5552 u106 106),Z2107,Z2107⟩,⟨Z2970,Z6090,Z2970,Z2970⟩⟩,⟨⟨(R Z561 u76 76),Z4331,Z7221,(R Z561 u76 76)⟩,⟨(R u93 Z1489 93),Z5274,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2322 109),Z5640,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6290 u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z959,Z4470,Z7384,Z959⟩,⟨Z1712,(R Z5366 u106 106),Z1712,Z1712⟩,⟨Z2522,Z5738,Z2522,Z2522⟩,⟨Z3463,Z6572,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,(R (R (R Z6838 u28 28) u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1190,(R Z4627 u103 103),Z7770,Z1190⟩,⟨Z1948,Z5478,Z1948,Z1948⟩,⟨Z2779,Z5935,Z2779,Z2779⟩⟩,⟨⟨(R u72 Z386 72),Z4234,Z7055,(R u72 Z386 72)⟩,⟨(R Z1383 u28 28),Z5212,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u44 Z2198 44),(R Z5571 u106 106),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3005,Z6138,Z3005,Z3005⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4362,Z7266,(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1505 29),(R Z5296 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5671,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3209,(R (R Z6400 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨Z992,Z4513,Z7522,Z992⟩,⟨Z1765,Z5387,Z1765,Z1765⟩,⟨(R u113 Z2554 113),(R Z5769 u106 106),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3547,Z6614,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,Z6678,(R u65 Z22 65)⟩,⟨(R Z1037 u88 88),Z4552,(R (R (R Z7587 u28 28) u64 64) u128 128),(R Z1037 u88 88)⟩,⟨Z1825,Z5417,Z1825,Z1825⟩,⟨(R u113 Z2612 113),(R Z5800 u106 106),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3875,(R (R Z6873 u64 64) u128 128),(R Z191 u76 76)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R Z4666 u106 106),(R (R Z7839 u64 64) u128 128),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z1986,Z5508,Z1986,Z1986⟩,⟨(R (R Z2838 u103 103) u120 120),Z6014,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4268,Z7137,(R u14 (R u12 Z471 12) 14)⟩,⟨Z1411,Z5237,Z1411,Z1411⟩,⟨(R u44 (R u12 Z2246 12) 44),Z5598,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z3038,Z6200,Z3038,Z3038⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4404,(R Z7321 u28 28),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1566 29),Z5327,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2421 109),Z5705,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3327,(R Z6500 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3680,(R (R Z6747 u64 64) u128 128),(R u1 Z39 1)⟩,⟨(R u24 Z1107 24),Z4582,(R (R (R Z7696 u28 28) u64 64) u128 128),(R u24 Z1107 24)⟩,⟨Z1848,Z5441,Z1848,Z1848⟩,⟨Z2670,(R Z5825 u103 103),Z2670,Z2670⟩⟩,⟨⟨(R u72 Z277 72),Z4194,Z6949,(R u72 Z277 72)⟩,⟨(R Z1330 u28 28),Z4702,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2041,(R Z5535 u106 106),Z2041,Z2041⟩,⟨(R u113 Z2933 113),Z6052,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z522 12),Z4307,Z7202,(R u12 Z522 12)⟩,⟨(R Z1465 u76 76),Z5256,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u45 Z2303 45),Z5620,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u44 Z3066 44),(R Z6252 u28 28),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z924,(R Z4444 u106 106),Z7354,Z924⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5347,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2509 113),Z5724,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3385,Z6550,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z87,Z3756,Z6797,Z87⟩,⟨(R u24 Z1149 24),Z4604,Z7738,(R u24 Z1149 24)⟩,⟨(R u109 Z1905 109),Z5462,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2734,(R Z5851 u106 106),Z2734,Z2734⟩⟩,⟨⟨(R u72 Z328 72),Z4216,(R (R Z7008 u64 64) u128 128),(R u72 Z328 72)⟩,⟨Z1353,Z5198,Z1353,Z1353⟩,⟨(R u44 Z2138 44),Z5557,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2983,(R (R Z6098 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R u12 Z567 12),(R Z4338 u103 103),(R Z7240 u28 28),(R u12 Z567 12)⟩,⟨(R u93 Z1493 93),(R Z5278 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2326 109),Z5646,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6358 u28 28),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z968,(R Z4486 u106 106),(R (R Z7394 u64 64) u128 128),Z968⟩,⟨Z1735,Z5373,Z1735,Z1735⟩,⟨(R u49 Z2526 49),Z5744,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3488,Z6584,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3826,Z6843,(R u65 Z125 65)⟩,⟨(R Z1195 u88 88),(R Z4639 u103 103),Z7782,(R Z1195 u88 88)⟩,⟨Z1960,(R Z5485 u103 103),Z1960,Z1960⟩,⟨(R Z2783 u120 120),Z5966,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4243,Z7082,(R u80 (R u72 Z394 72) 80)⟩,⟨Z1389,Z5217,Z1389,Z1389⟩,⟨Z2209,Z5576,Z2209,Z2209⟩,⟨Z3012,Z6152,Z3012,Z3012⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4370,Z7279,(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1509 29),Z5301,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2381 u78 78) u106 106),Z5677,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨(R Z3234 u64 64),Z6414,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z999,(R Z4522 u103 103),Z7533,Z999⟩,⟨Z1789,(R Z5391 u103 103),Z1789,Z1789⟩,⟨(R u113 Z2558 113),Z5774,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3570,Z6622,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3641,Z6690,(R u65 Z26 65)⟩,⟨Z1042,(R Z4557 u103 103),(R (R Z7596 u64 64) u128 128),Z1042⟩,⟨(R u44 Z1829 44),Z5425,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2616 113),Z5806,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3879,Z6887,(R u65 Z226 65)⟩,⟨(R u93 Z1286 93),(R Z4671 u106 106),(R (R Z7851 u64 64) u128 128),(R u93 Z1286 93)⟩,⟨Z1996,Z5516,Z1996,Z1996⟩,⟨(R u56 (R u24 Z2844 24) 56),Z6022,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u14 Z478 14),Z4278,(R (R Z7162 u64 64) u128 128),(R u14 Z478 14)⟩,⟨Z1443,Z5241,Z1443,Z1443⟩,⟨(R u44 (R u12 Z2251 12) 44),Z5603,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3044,Z6210,Z3044,Z3044⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4416,Z7327,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1580 93),Z5331,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2470 80),(R Z5710 u106 106),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3339,(R Z6514 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3689,Z6755,(R u1 Z44 1)⟩,⟨Z1128,Z4587,(R Z7707 u28 28),Z1128⟩,⟨Z1856,Z5448,Z1856,Z1856⟩,⟨(R Z2677 u120 120),(R Z5830 u103 103),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z292,Z4199,Z6955,Z292⟩,⟨Z1337,Z4707,Z1337,Z1337⟩,⟨(R Z2052 u8 8),Z5541,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2949,Z6066,Z2949,Z2949⟩⟩,⟨⟨Z551,Z4316,Z7209,Z551⟩,⟨(R u29 Z1476 29),(R Z5261 u106 106),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2314 109),(R Z5627 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3093,Z6262,Z3093,Z3093⟩⟩,⟨⟨Z930,Z4450,Z7362,Z930⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5352,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2513 113),(R Z5729 u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3451,Z6558,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,Z6809,(R u1 Z91 1)⟩,⟨(R u24 Z1155 24),Z4616,(R (R Z7747 u64 64) u128 128),(R u24 Z1155 24)⟩,⟨Z1924,(R Z5466 u106 106),Z1924,Z1924⟩,⟨(R u56 Z2749 56),Z5856,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u72 Z334 72),(R Z4222 u103 103),(R (R Z7015 u64 64) u128 128),(R u72 Z334 72)⟩,⟨Z1357,Z5202,Z1357,Z1357⟩,⟨(R u44 Z2147 44),(R Z5561 u103 103),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z2993 u106 106),Z6114,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z4344 u106 106),(R (R (R Z7247 u28 28) u64 64) u128 128),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1497 93),Z5283,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2331 45),Z5654,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3158,Z6367,Z3158,Z3158⟩⟩,⟨⟨Z980,Z4494,Z7492,Z980⟩,⟨Z1751,Z5377,Z1751,Z1751⟩,⟨(R u49 Z2530 49),Z5752,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3496,Z6594,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3843,(R (R Z6847 u64 64) u128 128),(R u65 Z129 65)⟩,⟨(R Z1199 u88 88),(R Z4644 u103 103),(R (R Z7793 u64 64) u128 128),(R Z1199 u88 88)⟩,⟨Z1967,(R Z5489 u106 106),Z1967,Z1967⟩,⟨Z2787,(R Z5986 u28 28),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z408 1),Z4248,Z7089,(R u1 Z408 1)⟩,⟨Z1395,Z5224,Z1395,Z1395⟩,⟨Z2232,Z5584,Z2232,Z2232⟩,⟨Z3023,Z6162,Z3023,Z3023⟩⟩,⟨⟨(R Z750 u13 13),Z4381,(R (R Z7286 u64 64) u128 128),(R Z750 u13 13)⟩,⟨(R u93 Z1530 93),Z5306,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2385 45),(R Z5685 u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3255,Z6426,Z3255,Z3255⟩⟩,⟨⟨(R u24 Z1008 24),(R Z4528 u106 106),Z7537,(R u24 Z1008 24)⟩,⟨(R Z1812 u103 103),(R Z5396 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2578 49),Z5781,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3578,Z6654,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3647,(R (R Z6698 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u93 Z1076 93),(R Z4562 u106 106),(R (R Z7611 u64 64) u128 128),(R u93 Z1076 93)⟩,⟨(R u44 Z1833 44),Z5432,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u56 Z2645 56),Z5815,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z247,Z3883,(R Z6906 u28 28),Z247⟩,⟨(R u93 Z1299 93),Z4682,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2003,(R Z5525 u106 106),Z2003,Z2003⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6032,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4286 u106 106),Z7175,(R (R Z509 u76 76) u106 106)⟩,⟨Z1450,Z5246,Z1450,Z1450⟩,⟨(R u44 (R u12 Z2255 12) 44),Z5608,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z3048,Z6220,Z3048,Z3048⟩⟩,⟨⟨Z904,Z4424,(R Z7343 u28 28),Z904⟩,⟨(R u93 Z1590 93),Z5335,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2494 49),Z5715,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3353,(R Z6522 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3715,Z6766,(R u65 Z64 65)⟩,⟨Z1141,(R Z4592 u103 103),(R (R (R Z7726 u28 28) u64 64) u128 128),Z1141⟩,⟨(R Z1865 u108 108),Z5453,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2682 49),(R Z5837 u103 103),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z315,Z4204,(R Z6982 u28 28),Z315⟩,⟨Z1344,Z4730,Z1344,Z1344⟩,⟨(R u72 Z2074 72),Z5546,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2959,Z6080,Z2959,Z2959⟩⟩,⟨⟨Z557,Z4324,(R (R Z7214 u64 64) u128 128),Z557⟩,⟨(R u93 Z1485 93),(R Z5269 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2318 109),(R Z5633 u106 106),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3102 u108 108),Z6280,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z934,Z4462,Z7371,Z934⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5358,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2517 113),(R Z5733 u106 106),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3456,(R (R Z6566 u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3771,(R Z6831 u28 28),(R u1 Z101 1)⟩,⟨Z1165,(R (R Z4622 u103 103) u106 106),(R (R Z7758 u64 64) u128 128),Z1165⟩,⟨Z1940,(R Z5473 u103 103),Z1940,Z1940⟩,⟨Z2769,Z5866,Z2769,Z2769⟩⟩,⟨⟨(R u72 Z380 72),(R Z4227 u106 106),(R Z7042 u28 28),(R u72 Z380 72)⟩,⟨Z1374,Z5208,Z1374,Z1374⟩,⟨Z2156,(R Z5566 u106 106),Z2156,Z2156⟩,⟨(R Z2997 u106 106),Z6130,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u14 Z688 14),Z4350,Z7252,(R u14 Z688 14)⟩,⟨(R u29 Z1501 29),(R Z5289 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2335 45),Z5661,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3205 u128 128),Z6386,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z986,Z4506,(R Z7513 u28 28),Z986⟩,⟨(R Z1760 u106 106),(R Z5382 u103 103),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2550 113),Z5760,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3503,Z6608,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3854,Z6853,(R u12 Z161 12)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z4651 u106 106),Z7806,(R u56 (R u24 Z1205 24) 56)⟩,⟨Z1972,Z5494,Z1972,Z1972⟩,⟨(R u56 Z2797 56),Z5994,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4254,(R (R Z7094 u64 64) u128 128),(R u65 Z440 65)⟩,⟨Z1402,(R Z5228 u106 106),Z1402,Z1402⟩,⟨(R Z2236 u108 108),Z5588,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3029,Z6170,Z3029,Z3029⟩⟩,⟨⟨Z776,Z4386,(R Z7309 u28 28),Z776⟩,⟨(R Z1552 u78 78),Z5313,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2395 45),(R Z5692 u106 106),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3261 u128 128),Z6434,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z1023,Z4535,Z7555,Z1023⟩,⟨(R Z1817 u103 103),(R Z5401 u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2589 49),(R Z5790 u103 103),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3596,Z6662,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3618,(R (R Z6672 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1031,Z4548,(R Z7580 u28 28),Z1031⟩,⟨Z1822,Z5410,Z1822,Z1822⟩,⟨(R u113 Z2603 113),(R Z5796 u106 106),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u72 Z180 72),Z3868,(R (R Z6862 u64 64) u128 128),(R u72 Z180 72)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R Z4662 u106 106),(R (R Z7816 u64 64) u128 128),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z1981,Z5502,Z1981,Z1981⟩,⟨(R Z2835 u120 120),Z6008,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z459,Z4262,Z7131,Z459⟩,⟨Z1408,Z5234,Z1408,Z1408⟩,⟨Z2241,Z5595,Z2241,Z2241⟩,⟨Z3034,Z6194,Z3034,Z3034⟩⟩,⟨⟨Z830,Z4398,Z7316,Z830⟩,⟨(R u29 Z1557 29),Z5321,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2411 109),Z5699,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3320,(R (R Z6448 u64 64) u128 128),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3675,(R (R Z6712 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1091,Z4572,(R Z7689 u28 28),Z1091⟩,⟨(R u44 Z1838 44),Z5437,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2663,(R (R Z5821 u103 103) u106 106),Z2663,Z2663⟩⟩,⟨⟨(R u14 Z267 14),Z3963,(R (R Z6931 u64 64) u128 128),(R u14 Z267 14)⟩,⟨Z1327,Z4692,Z1327,Z1327⟩,⟨Z2035,Z5531,Z2035,Z2035⟩,⟨(R u49 Z2907 49),Z6046,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u12 Z515 12),Z4296,Z7182,(R u12 Z515 12)⟩,⟨(R Z1462 u76 76),(R Z5251 u106 106),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u44 (R u12 Z2262 12) 44),Z5616,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z3054,Z6238,Z3054,Z3054⟩⟩,⟨⟨Z921,(R Z4438 u103 103),(R Z7351 u28 28),Z921⟩,⟨(R u93 Z1595 93),Z5343,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2506 113),Z5720,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3375,Z6538,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3738,(R (R Z6778 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1146,Z4600,Z7735,Z1146⟩,⟨(R Z1870 u108 108),Z5458,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2719 113),(R Z5844 u106 106),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z323 u8 8),Z4212,Z6995,(R Z323 u8 8)⟩,⟨Z1349,Z5195,Z1349,Z1349⟩,⟨(R u109 Z2121 109),Z5553,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2973,Z6092,Z2973,Z2973⟩⟩,⟨⟨(R Z562 u76 76),Z4332,Z7224,(R Z562 u76 76)⟩,⟨(R u93 Z1490 93),Z5275,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2323 109),Z5641,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6291 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z960,Z4474,(R (R Z7387 u64 64) u128 128),Z960⟩,⟨Z1723,Z5367,Z1723,Z1723⟩,⟨(R u49 Z2523 49),Z5740,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3464,Z6578,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,Z6839,(R u65 Z116 65)⟩,⟨Z1191,(R Z4628 u103 103),Z7771,Z1191⟩,⟨Z1949,Z5480,Z1949,Z1949⟩,⟨Z2780,Z5939,Z2780,Z2780⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4235,(R Z7057 u28 28),(R u80 (R u72 Z388 72) 80)⟩,⟨(R Z1384 u28 28),Z5213,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u44 Z2199 44),Z5572,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3006,Z6140,Z3006,Z3006⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4363,Z7268,(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5297 u106 106),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2357 109),(R Z5672 u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3211,(R Z6406 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z993,Z4515,Z7525,Z993⟩,⟨Z1770,Z5388,Z1770,Z1770⟩,⟨(R u113 Z2555 113),(R Z5771 u106 106),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3563,Z6616,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,Z6680,(R u65 Z23 65)⟩,⟨(R Z1038 u88 88),Z4553,Z7588,(R Z1038 u88 88)⟩,⟨(R u44 Z1826 44),Z5421,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2613 113),(R Z5801 u106 106),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3876,(R (R Z6877 u64 64) u128 128),(R u1 Z195 1)⟩,⟨Z1254,(R Z4667 u106 106),(R (R Z7845 u64 64) u128 128),Z1254⟩,⟨Z1987,Z5511,Z1987,Z1987⟩,⟨(R Z2839 u103 103),Z6016,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4270,(R (R Z7144 u64 64) u128 128),(R u14 (R u12 Z472 12) 14)⟩,⟨Z1412,Z5238,Z1412,Z1412⟩,⟨(R u44 Z2247 44),(R Z5600 u103 103),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3041,Z6202,Z3041,Z3041⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4410,Z7322,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1567 29),Z5328,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2424 109),Z5706,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3328,(R Z6502 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3682,Z6751,(R u1 Z40 1)⟩,⟨(R u24 Z1108 24),Z4583,(R Z7697 u28 28),(R u24 Z1108 24)⟩,⟨Z1850,Z5442,Z1850,Z1850⟩,⟨Z2674,(R Z5826 u103 103),Z2674,Z2674⟩⟩,⟨⟨(R u72 Z285 72),Z4195,Z6950,(R u72 Z285 72)⟩,⟨(R Z1333 u28 28),Z4703,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u56 Z2042 56),Z5536,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u113 Z2934 113),(R Z6058 u28 28),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z524,Z4308,(R Z7204 u28 28),Z524⟩,⟨(R u29 Z1468 29),Z5258,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2304 45),Z5624,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3080,Z6254,Z3080,Z3080⟩⟩,⟨⟨Z926,Z4446,Z7356,Z926⟩,⟨(R u80 Z1638 80),Z5349,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2510 113),(R (R Z5725 u103 103) u106 106),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3432,Z6552,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z88,Z3758,(R (R Z6805 u64 64) u128 128),Z88⟩,⟨(R u24 Z1151 24),Z4612,(R (R Z7740 u64 64) u128 128),(R u24 Z1151 24)⟩,⟨(R u109 Z1906 109),Z5463,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2736 56),(R Z5852 u106 106),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u72 Z329 72),Z4218,Z7010,(R u72 Z329 72)⟩,⟨Z1354,Z5199,Z1354,Z1354⟩,⟨(R u44 Z2139 44),Z5558,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2985,(R (R Z6100 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R Z4339 u103 103),(R Z7243 u28 28),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u93 Z1494 93),Z5279,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2328 109),Z5650,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6360 u28 28),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z969,(R Z4487 u106 106),(R (R Z7396 u64 64) u128 128),Z969⟩,⟨Z1736,(R Z5374 u103 103),Z1736,Z1736⟩,⟨(R u49 Z2527 49),Z5745,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3489,Z6586,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3827,Z6844,(R u65 Z126 65)⟩,⟨(R Z1196 u88 88),(R Z4640 u103 103),Z7783,(R Z1196 u88 88)⟩,⟨Z1962,(R Z5486 u103 103),Z1962,Z1962⟩,⟨(R Z2784 u120 120),Z5974,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4244,(R Z7084 u28 28),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1391,Z5219,Z1391,Z1391⟩,⟨Z2215,Z5578,Z2215,Z2215⟩,⟨Z3016,Z6154,Z3016,Z3016⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4372,Z7280,(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5302,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2382,Z5679,Z2382,Z2382⟩,⟨(R Z3235 u64 64),Z6416,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u24 Z1001 24),(R Z4523 u103 103),Z7534,(R u24 Z1001 24)⟩,⟨Z1799,(R Z5392 u103 103),Z1799,Z1799⟩,⟨Z2575,Z5776,Z2575,Z2575⟩,⟨Z3572,Z6624,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3642,Z6692,(R u65 Z27 65)⟩,⟨(R u29 Z1044 29),(R Z4558 u103 103),Z7597,(R u29 Z1044 29)⟩,⟨Z1830,Z5426,Z1830,Z1830⟩,⟨(R u113 Z2617 113),Z5808,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3880,(R (R Z6900 u64 64) u128 128),(R u65 Z227 65)⟩,⟨(R u93 Z1287 93),(R Z4672 u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1998,Z5521,Z1998,Z1998⟩,⟨(R u56 (R u24 Z2847 24) 56),(R (R Z6026 u64 64) u128 128),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4280,(R (R Z7166 u64 64) u128 128),(R (R Z506 u76 76) u78 78)⟩,⟨Z1444,Z5242,Z1444,Z1444⟩,⟨(R u44 (R u12 Z2252 12) 44),Z5605,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z3045,Z6214,Z3045,Z3045⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4418,Z7328,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1581 93),(R Z5332 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2476 80),Z5711,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3341,(R Z6516 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3691,Z6756,(R u1 Z45 1)⟩,⟨Z1138,Z4588,(R (R (R Z7711 u28 28) u64 64) u128 128),Z1138⟩,⟨Z1857,Z5449,Z1857,Z1857⟩,⟨Z2678,(R Z5831 u103 103),Z2678,Z2678⟩⟩,⟨⟨(R Z298 u78 78),Z4200,Z6956,(R Z298 u78 78)⟩,⟨Z1341,Z4708,Z1341,Z1341⟩,⟨Z2067,Z5542,Z2067,Z2067⟩,⟨Z2952,Z6068,Z2952,Z2952⟩⟩,⟨⟨Z554,Z4318,Z7210,Z554⟩,⟨(R u29 Z1477 29),Z5262,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2315 109),(R Z5629 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6264,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z931,Z4451,Z7364,Z931⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5354,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2514 113),(R Z5730 u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3452,Z6560,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3764,Z6810,(R u1 Z92 1)⟩,⟨(R u24 Z1158 24),Z4618,Z7754,(R u24 Z1158 24)⟩,⟨Z1931,Z5468,Z1931,Z1931⟩,⟨(R u56 Z2750 56),Z5860,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z340,(R Z4223 u103 103),(R (R Z7026 u64 64) u128 128),Z340⟩,⟨Z1358,Z5203,Z1358,Z1358⟩,⟨(R u44 Z2150 44),(R Z5563 u103 103),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2994,Z6118,Z2994,Z2994⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4346,Z7248,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1498 93),Z5284,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2332 45),(R Z5656 u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3181 u64 64),Z6368,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z983,Z4495,Z7495,Z983⟩,⟨Z1754,Z5379,Z1754,Z1754⟩,⟨(R u49 Z2531 49),(R Z5753 u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3498,(R (R Z6598 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3847,Z6848,(R u65 Z130 65)⟩,⟨Z1200,(R Z4647 u103 103),(R (R Z7796 u64 64) u128 128),Z1200⟩,⟨Z1968,(R Z5491 u106 106),Z1968,Z1968⟩,⟨(R u56 Z2789 56),(R Z5988 u28 28),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u1 Z414 1),Z4250,Z7091,(R u1 Z414 1)⟩,⟨Z1396,Z5225,Z1396,Z1396⟩,⟨Z2233,Z5585,Z2233,Z2233⟩,⟨Z3024,Z6164,Z3024,Z3024⟩⟩,⟨⟨(R u80 Z755 80),Z4382,(R (R Z7289 u64 64) u128 128),(R u80 Z755 80)⟩,⟨(R u93 Z1531 93),Z5310,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2386 45),(R Z5686 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3258 u128 128),Z6428,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z1017,Z4531,(R (R Z7538 u64 64) u128 128),Z1017⟩,⟨(R Z1813 u103 103),(R Z5397 u106 106),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2579 49),Z5782,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3589,Z6656,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3649,(R (R Z6700 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u93 Z1077 93),(R Z4564 u106 106),(R (R Z7622 u64 64) u128 128),(R u93 Z1077 93)⟩,⟨Z1834,Z5433,Z1834,Z1834⟩,⟨(R u56 Z2646 56),Z5816,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R u14 Z255 14),Z3884,Z6907,(R u14 Z255 14)⟩,⟨Z1304,Z4686,Z1304,Z1304⟩,⟨Z2030,Z5526,Z2030,Z2030⟩,⟨(R u56 (R u24 Z2856 24) 56),Z6034,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z4288 u106 106),(R Z7177 u28 28),(R (R Z510 u78 78) u106 106)⟩,⟨Z1452,Z5247,Z1452,Z1452⟩,⟨(R u44 (R u12 Z2257 12) 44),(R Z5609 u103 103),(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z3049,Z6222,Z3049,Z3049⟩⟩,⟨⟨Z906,Z4426,(R Z7345 u28 28),Z906⟩,⟨(R u93 Z1591 93),Z5337,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2496 49),Z5716,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3357,(R (R (R Z6530 u28 28) u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,(R Z6768 u28 28),(R u65 Z65 65)⟩,⟨(R Z1142 u88 88),(R Z4594 u106 106),(R (R (R Z7729 u28 28) u64 64) u128 128),(R Z1142 u88 88)⟩,⟨(R Z1866 u108 108),Z5454,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2705,(R Z5838 u106 106),Z2705,Z2705⟩⟩,⟨⟨Z318,Z4206,(R Z6984 u28 28),Z318⟩,⟨Z1345,Z4731,Z1345,Z1345⟩,⟨(R (R Z2077 u103 103) u120 120),Z5549,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2962,Z6082,Z2962,Z2962⟩⟩,⟨⟨Z558,Z4326,(R Z7216 u28 28),Z558⟩,⟨(R u93 Z1486 93),(R Z5270 u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2319 109),(R Z5636 u106 106),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3103 u108 108) u128 128),Z6282,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨Z936,Z4463,Z7373,Z936⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5363,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2518 113),(R Z5735 u106 106),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3458,(R (R Z6567 u64 64) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3773,(R Z6833 u28 28),(R u1 Z102 1)⟩,⟨Z1167,(R (R Z4623 u103 103) u106 106),(R (R Z7762 u64 64) u128 128),Z1167⟩,⟨Z1943,(R Z5474 u106 106),Z1943,Z1943⟩,⟨Z2770,Z5867,Z2770,Z2770⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4228 u106 106),Z7045,(R u80 (R u72 Z381 72) 80)⟩,⟨Z1380,Z5209,Z1380,Z1380⟩,⟨Z2161,(R Z5567 u106 106),Z2161,Z2161⟩,⟨(R Z2998 u106 106),Z6132,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u14 Z689 14),Z4351,Z7257,(R u14 Z689 14)⟩,⟨(R u29 Z1502 29),(R Z5291 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z5665 u106 106),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R Z3206 u128 128),Z6390,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z988,Z4507,(R Z7516 u28 28),Z988⟩,⟨Z1761,(R Z5383 u106 106),Z1761,Z1761⟩,⟨(R u113 Z2551 113),(R Z5766 u103 103),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3505,Z6610,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3855,(R (R Z6855 u64 64) u128 128),(R Z164 u8 8)⟩,⟨(R u24 Z1206 24),(R Z4652 u106 106),(R (R Z7807 u64 64) u128 128),(R u24 Z1206 24)⟩,⟨Z1973,Z5496,Z1973,Z1973⟩,⟨Z2807,Z5996,Z2807,Z2807⟩⟩,⟨⟨(R u65 Z441 65),Z4256,(R (R Z7106 u64 64) u128 128),(R u65 Z441 65)⟩,⟨Z1403,Z5229,Z1403,Z1403⟩,⟨(R Z2237 u108 108),(R Z5590 u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3030,Z6171,Z3030,Z3030⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4388,Z7310,(R u80 (R u72 Z811 72) 80)⟩,⟨Z1553,Z5317,Z1553,Z1553⟩,⟨(R u45 Z2396 45),Z5693,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3263,Z6436,Z3263,Z3263⟩⟩,⟨⟨Z1024,Z4536,(R (R Z7556 u64 64) u128 128),Z1024⟩,⟨Z1818,Z5403,Z1818,Z1818⟩,⟨(R u49 Z2590 49),(R Z5791 u103 103),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3613,Z6664,Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38883 ok38883)
