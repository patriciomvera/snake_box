import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s36601 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211529) (lf 6125057697579801018376) (lf 57349)) (node (lf 85837127663780156267462668) (lf 878297596123529256) (lf 8781713118765142343716) (lf 85837127663780156267462668)) (node (lf 9224227824150015983770) (lf 7896161312436369653788) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523620447) (lf 698139315632504846) (lf 8523620447) (lf 8523620447))) (node (node (lf 22541666230281) (lf 3342661) (lf 1153035863212032012) (lf 22541666230281)) (node (lf 57727112241189) (lf 963875884313002048) (lf 1153035867104346182) (lf 57727112241189)) (node (lf 6912811079) (lf 117661435084876) (lf 6912811079) (lf 6912811079)) (node (lf 9003074085041038983332) (lf 1071941933532561430) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 95667176464522) (lf 3473789) (lf 7305739396888977145876) (lf 95667176464522)) (node (lf 4362461229) (lf 9664266256) (lf 4362461229) (lf 4362461229)) (node (lf 7449665551) (lf 1135007169977434156) (lf 7449665551) (lf 7449665551)) (node (lf 1144045712696983726) (lf 1062940781927301158) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 6641530511650192507012) (lf 13087506460) (lf 882806686598234144) (lf 6641530511650192507012)) (node (lf 135801968320663) (lf 1134990677302935576) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430134423) (lf 137998641618964) (lf 14430134423) (lf 14430134423)) (node (lf 2105589) (lf 1130538760359821392) (lf 2105589) (lf 2105589)))) (node (node (node (lf 1597579) (lf 3162391) (lf 1153022668803866632) (lf 1597579)) (node (lf 10625612834976674545680) (lf 105564055535660) (lf 8781713119864653971494) (lf 10625612834976674545680)) (node (lf 16980091061) (lf 11677319212) (lf 16980091061) (lf 16980091061)) (node (lf 15101321425) (lf 1130517865209397262) (lf 15101321425) (lf 15101321425))) (node (node (lf 92919001391241) (lf 3375445) (lf 1107963581577822222) (lf 92919001391241)) (node (lf 57728185999369) (lf 138551552344136) (lf 8781713156148537688168) (lf 57728185999369)) (node (lf 57729796874309) (lf 918826688060948520) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 108862053597216) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361882121) (lf 756694357259911184) (lf 9076861015148939018260) (lf 44531361882121)) (node (lf 532497) (lf 918813493921415184) (lf 532497) (lf 532497)) (node (lf 5436448841) (lf 1135030259721961516) (lf 5436448841) (lf 5436448841)) (node (lf 2007157) (lf 1130531062167699512) (lf 2007157) (lf 2007157))) (node (node (lf 118209782145171) (lf 918820090991370268) (lf 1098987168514752544) (lf 118209782145171)) (node (lf 31339638497305) (lf 7822338305145354944536) (lf 31339638497305) (lf 31339638497305)) (node (lf 1843353) (lf 747682759421771784) (lf 1843353) (lf 1843353)) (node (lf 2056427) (lf 1108015258624950299) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10000343173) (lf 3227941) (lf 8707908112678497615880) (lf 10000343173)) (node (lf 99517145063557) (lf 864786796906020910) (lf 1153035866164822072) (lf 99517145063557)) (node (lf 4362543137) (lf 116559910174766) (lf 4362543137) (lf 4362543137)) (node (lf 1876163) (lf 1130494775867523092) (lf 1876163) (lf 1876163))) (node (node (lf 1155085) (lf 3375457) (lf 8707908115977032499214) (lf 1155085)) (node (lf 1044936279962452104) (lf 1008922877850550356) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 59928820162573) (lf 7084369471799921393704) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 747687708499165220) (lf 16040943819) (lf 16040943819))) (node (node (lf 1204243) (lf 1134986279256612880) (lf 8560172038198548529174) (lf 1204243)) (node (lf 93089501971846011145191444) (lf 6641530511643681980440) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8929188018558074372242) (lf 7896071253637961613364) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664330421) (lf 1130531062973005892) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 31338296188949) (lf 548908) (lf 140753461166112) (lf 31338296188949)) (node (lf 12416639129) (lf 139648446742556) (lf 12416639129) (lf 12416639129)) (node (lf 2056415) (lf 1098963530357309448) (lf 2056415) (lf 2056415)) (node (lf 115457101795695841518534718) (lf 5460866824533992112136) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4764852231) (lf 3277113) (lf 936825693675978764) (lf 4764852231)) (node (lf 96218610196615) (lf 963877534721294388) (lf 9002947964452679057476) (lf 96218610196615)) (node (lf 1663171) (lf 116560447045686) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 140754333892628) (lf 7047258149) (lf 7047258149))) (node (node (lf 112710479126669) (lf 3285391) (lf 891794094777696276) (lf 112710479126669)) (node (lf 4228243495) (lf 6715299469142098378768) (lf 4228243495) (lf 4228243495)) (node (lf 114912724033677) (lf 819750793317302316) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135037413930598604) (lf 1098968479434702884) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 46731190542357) (lf 83567716098072) (lf 882795691481792544) (lf 46731190542357)) (node (lf 1499191) (lf 117657945423896) (lf 1499191) (lf 1499191)) (node (lf 16443416773) (lf 1008911876090298432) (lf 16443416773) (lf 16443416773)) (node (lf 16577650871) (lf 1071965573368102982) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416393353) (lf 14228414548) (lf 8560172045895129923620) (lf 12416393353)) (node (lf 94905178124558540946620442) (lf 7895990175650529263644) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369933) (lf 1130504670935449612) (lf 8389369933) (lf 8389369933)) (node (lf 17248821441) (lf 7231799291609604079624) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326217) (lf 8707601867903835865096) (lf 77978150488493595035746308)) (node (lf 990895282651873420) (lf 954870334661230632) (lf 1153052357497307172) (lf 990895282651873420)) (node (lf 4362575901) (lf 9372080982320913285148) (lf 4362575901) (lf 4362575901)) (node (lf 15101321431) (lf 85221680873486) (lf 15101321431) (lf 15101321431))) (node (node (lf 79790579942186610048679940) (lf 3342663) (lf 9076861010750892507148) (lf 79790579942186610048679940)) (node (lf 31338833174537) (lf 1135012667535679552) (lf 1153049061244076102) (lf 31338833174537)) (node (lf 98531217821732469624815622) (lf 123159530176596) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 1130538756467507222) (lf 7047274535) (lf 7047274535))) (node (node (lf 9346855575561) (lf 3383707) (lf 7674728321559367811092) (lf 9346855575561)) (node (lf 3154452497) (lf 123154966773776) (lf 3154452497) (lf 3154452497)) (node (lf 1712209) (lf 1008911876090232876) (lf 1712209) (lf 1712209)) (node (lf 909417) (lf 1098969578946330662) (lf 909417) (lf 909417))) (node (node (lf 7822230220957683957892) (lf 107212853051420) (lf 1062950674377408544) (lf 7822230220957683957892)) (node (lf 9076626847213796245654) (lf 7084360455804573614104) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14430036119) (lf 138005084799003) (lf 14430036119) (lf 14430036119)) (node (lf 2007225) (lf 1071984265065775208) (lf 2007225) (lf 2007225)))) (node (node (node (lf 1089541) (lf 3424537) (lf 9076680864566774104072) (lf 1089541)) (node (lf 352291) (lf 13086818348) (lf 7305793459875714990136) (lf 352291)) (node (lf 8523358271) (lf 589868) (lf 8523358271) (lf 8523358271)) (node (lf 17248821457) (lf 1071941932995690510) (lf 17248821457) (lf 17248821457))) (node (node (lf 756688309476966532) (lf 3359063) (lf 7305649321597894688782) (lf 756688309476966532)) (node (lf 101716168335497) (lf 963882481382768716) (lf 9076870070726705397868) (lf 101716168335497)) (node (lf 12101424440460528091144) (lf 1134999473395957800) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 9076870068535266164902) (lf 127553751547936) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44532435656713) (lf 783715955024183312) (lf 882787994900365334) (lf 44532435656713)) (node (lf 12148170899) (lf 783705504831881232) (lf 12148170899) (lf 12148170899)) (node (lf 53331750363153) (lf 7822239238048180518958) (lf 53331750363153) (lf 53331750363153)) (node (lf 13724904574675183108148) (lf 1098979474550980664) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 963870386017198226) (lf 963856087936163868) (lf 1062963868517138464) (lf 963870386017198226)) (node (lf 11511025036863824265240) (lf 92369446043676) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 761931) (lf 882790748243132424) (lf 761931) (lf 761931)) (node (lf 14020088513050138345532) (lf 140753327317100) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 11074117765) (lf 3162407) (lf 8781713103371979554824) (lf 11074117765)) (node (lf 810740302977712260) (lf 918841538044854318) (lf 1153051259327840312) (lf 810740302977712260)) (node (lf 1153027620231151800) (lf 139649654702126) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 1130511268542185492) (lf 1892547) (lf 1892547))) (node (node (lf 42333143965709) (lf 3490145) (lf 1153051256509267982) (lf 42333143965709)) (node (lf 11745452171) (lf 1144030866671910996) (lf 11745452171) (lf 11745452171)) (node (lf 100344237589254090412032012) (lf 9297978760649094119464) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8389501035) (lf 882795697320525860) (lf 8389501035) (lf 8389501035))) (node (node (lf 12013707411) (lf 10939990040) (lf 8560181045397803286550) (lf 12013707411)) (node (lf 134702322573461) (lf 7822122132363240767512) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135158293) (lf 1008905279020531764) (lf 64327135158293) (lf 64327135158293)) (node (lf 69826975031351) (lf 1130534361507938372) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10330428900450345598996) (lf 13087653934) (lf 6789149506826970382372) (lf 10330428900450345598996)) (node (lf 101716973658265) (lf 756690504137375772) (lf 101716973658265) (lf 101716973658265)) (node (lf 1728667) (lf 140747891343368) (lf 1728667) (lf 1728667)) (node (lf 9445881521099733975230) (lf 666607513789169672) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9597689991) (lf 3522875) (lf 1107962482066194444) (lf 9597689991)) (node (lf 127004935774343) (lf 1135006073083625524) (lf 9003056050843736145988) (lf 127004935774343)) (node (lf 97926090784102505085681668) (lf 139650191573046) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564517) (lf 1130494776001740822) (lf 7852564517) (lf 7852564517))) (node (node (lf 918813498284261508) (lf 3277173) (lf 1071938082556870676) (lf 918813498284261508)) (node (lf 25841409253391) (lf 85771570872336) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886822541) (lf 1144009971319816236) (lf 130305886822541) (lf 130305886822541)) (node (lf 1040495) (lf 140748495478820) (lf 1040495) (lf 1040495))) (node (node (lf 83418980840614172431630340) (lf 918841536568459288) (lf 1062939679260966944) (lf 83418980840614172431630340)) (node (lf 31339772698647) (lf 6420223625954293252120) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002017000365523092) (lf 7896161332227578953792) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310192311) (lf 1130538759688732742) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1286299) (lf 14362894422) (lf 8707755005684329529380) (lf 1286299)) (node (lf 1548443) (lf 7527091322972686172188) (lf 1548443) (lf 1548443)) (node (lf 15101305037) (lf 1130512367516958732) (lf 15101305037) (lf 15101305037)) (node (lf 3195139) (lf 9076473698983914684424) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335429) (lf 3178765) (lf 8560036922513145774088) (lf 1335429)) (node (lf 53328528777241) (lf 1134999476013858856) (lf 7305793449980110340134) (lf 53328528777241)) (node (lf 8389107765) (lf 105564391079976) (lf 8389107765) (lf 8389107765)) (node (lf 1843297) (lf 1130494775464869902) (lf 1843297) (lf 1843297))) (node (node (lf 79791760605869320014209030) (lf 3440973) (lf 6051198666989325418510) (lf 79791760605869320014209030)) (node (lf 2751766537) (lf 112163272884296) (lf 1153052359779008582) (lf 2751766537)) (node (lf 1035945575395639430) (lf 139652339056726) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798631) (lf 137999715434528) (lf 7986798631) (lf 7986798631))) (node (node (lf 18143082831881) (lf 3506559) (lf 7674737328758622568468) (lf 18143082831881)) (node (lf 385041) (lf 6420223621556246741008) (lf 385041) (lf 385041)) (node (lf 5436448785) (lf 954875276826345516) (lf 5436448785) (lf 5436448785)) (node (lf 860241) (lf 140754334040102) (lf 860241) (lf 860241))) (node (node (lf 47832446984211) (lf 819740898585133084) (lf 936856480001851424) (lf 47832446984211)) (node (lf 35737953558581) (lf 819738699897421848) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101255893) (lf 1130481580922486792) (lf 15101255893) (lf 15101255893)) (node (lf 1908921) (lf 1108013062084804712) (lf 1908921) (lf 1908921)))) (node (node (node (lf 4630585349) (lf 3473693) (lf 9076689871766028861448) (lf 4630585349)) (node (lf 1466531) (lf 117658683621420) (lf 9076680890955053170744) (lf 1466531)) (node (lf 12953575607) (lf 15033172012) (lf 12953575607) (lf 12953575607)) (node (lf 827459) (lf 140754333843470) (lf 827459) (lf 827459))) (node (node (lf 5033271307) (lf 3490135) (lf 9002749776382260445198) (lf 5033271307)) (node (lf 128105521160357) (lf 1008918479804039244) (lf 128105521160357) (lf 128105521160357)) (node (lf 5167996939) (lf 7527055300772736909352) (lf 5167996939) (lf 5167996939)) (node (lf 15638257833) (lf 138004682096672) (lf 15638257833) (lf 15638257833))) (node (node (lf 114908697059465) (lf 864780748316999696) (lf 1062931982679539734) (lf 114908697059465)) (node (lf 8929043885775664726162) (lf 7527136352371890192400) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027423888) (lf 1144009971320029230) (lf 14027423888) (lf 14027423888)) (node (lf 139104664576213) (lf 140754334187576) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1253401) (lf 1134992876326379548) (lf 1062977062656868384) (lf 1253401)) (node (lf 101717107974313) (lf 100066027552796) (lf 101717107974313) (lf 101717107974313)) (node (lf 680011) (lf 936833943771676680) (lf 680011) (lf 680011)) (node (lf 9445872513900345131196) (lf 1108016360619688046) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13221798021) (lf 3309863) (lf 1153052355618258952) (lf 13221798021)) (node (lf 1026919682161262724) (lf 864790095440904244) (lf 8707755023276515573828) (lf 1026919682161262724)) (node (lf 140750441906360) (lf 112162266251316) (lf 140750441906360) (lf 140750441906360)) (node (lf 1925283) (lf 1130517865612050452) (lf 1925283) (lf 1925283))) (node (node (lf 81000833945388945089052676) (lf 3195235) (lf 7231799298206673846292) (lf 81000833945388945089052676)) (node (lf 3020251149) (lf 1135030259721961539) (lf 3020251149) (lf 3020251149)) (node (lf 100344827939109294114897932) (lf 8265006128515753967656) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315497005) (lf 936838887815544859) (lf 7315497005) (lf 7315497005))) (node (node (lf 7748434236364146507923) (lf 89620398571544) (lf 8707800033984021921814) (lf 7748434236364146507923)) (node (lf 103915996881045) (lf 10200907800) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544200348022960848916) (lf 9371909858729212428340) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 17114783987) (lf 1130538759554515012) (lf 17114783987) (lf 17114783987))) (node (node (lf 101715094462613) (lf 13087719478) (lf 9002758795676143108132) (lf 101715094462613)) (node (lf 12953526441) (lf 810733698323677212) (lf 12953526441) (lf 12953526441)) (node (lf 1810525) (lf 1130484879725854732) (lf 1810525) (lf 1810525)) (node (lf 141304359002337) (lf 7305577260705321746440) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 10134610055) (lf 3506497) (lf 7305649320498383061004) (lf 10134610055)) (node (lf 8486322024707362447522) (lf 1135007172595253302) (lf 9076861041537218084932) (lf 8486322024707362447522)) (node (lf 117111747289221) (lf 117660629778496) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241477) (lf 1130511268676403222) (lf 15638241477) (lf 15638241477))) (node (node (lf 1171471) (lf 3342711) (lf 6125057704176870785044) (lf 1171471)) (node (lf 131403384938639) (lf 702640711539064848) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132620) (lf 954862082686615596) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735087) (lf 882796796832153638) (lf 8523735087) (lf 8523735087))) (node (node (lf 117108525670547) (lf 963853888912908312) (lf 140748494503968) (lf 117108525670547)) (node (lf 34638307581975) (lf 756688305114120216) (lf 34638307581975) (lf 34638307581975)) (node (lf 65427317907527) (lf 9371909865326282195008) (lf 65427317907527) (lf 65427317907527)) (node (lf 2023669) (lf 1130531063778312272) (lf 2023669) (lf 2023669))) (node (node (lf 18143888187405) (lf 16912769148) (lf 8707800041680603316260) (lf 18143888187405)) (node (lf 1564827) (lf 8265006121918684200988) (lf 1564827) (lf 1564827)) (node (lf 16980353237) (lf 1062934733606715404) (lf 16980353237) (lf 16980353237)) (node (lf 3293443) (lf 882780298318970888) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335431) (lf 3293453) (lf 7305739390291907379208) (lf 1335431)) (node (lf 35736342700049) (lf 98960543219756) (lf 8707755006783841157158) (lf 35736342700049)) (node (lf 12953559221) (lf 117659019165736) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457348640) (lf 1130511268139532302) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 92919001325703) (lf 3359055) (lf 891790796242812942) (lf 92919001325703)) (node (lf 57727112224777) (lf 117653516124227) (lf 9076843033735778336848) (lf 57727112224777)) (node (lf 40136939708425) (lf 783718697226567720) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 138001057775648) (lf 15638257863) (lf 15638257863))) (node (node (lf 44532435656719) (lf 684626312694005776) (lf 8560226080294565445652) (lf 44532435656719)) (node (lf 532525) (lf 810727101253910544) (lf 532525) (lf 532525)) (node (lf 794705) (lf 1144026463994478636) (lf 794705) (lf 794705)) (node (lf 16443662515) (lf 1130512370469748792) (lf 16443662515) (lf 16443662515))) (node (node (lf 100615582834835) (lf 878307490923020316) (lf 140750642249760) (lf 100615582834835)) (node (lf 35737953558553) (lf 7896071238244798824472) (lf 35737953558553) (lf 35737953558553)) (node (lf 1761433) (lf 1130485978969063432) (lf 1761433) (lf 1761433)) (node (lf 1040507) (lf 1071986464089030764) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2483200005) (lf 3244321) (lf 8781587002582412951560) (lf 2483200005)) (node (lf 88255274414894044227608610) (lf 138551552344108) (lf 8707755016679445807160) (lf 88255274414894044227608610)) (node (lf 17114325175) (lf 100067235512366) (lf 17114325175) (lf 17114325175)) (node (lf 106994141370981130044981282) (lf 137998641659924) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624254603) (lf 3473755) (lf 8707754993589701623822) (lf 13624254603)) (node (lf 1044936279962468516) (lf 963886879429279828) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1053954476615417994) (lf 7084360464600666636328) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449976939) (lf 135248185573408) (lf 7449976939) (lf 7449976939))) (node (node (lf 936828446616682632) (lf 954842291477438480) (lf 7674584207470803320854) (lf 936828446616682632)) (node (lf 31339638464533) (lf 9372080975723843518480) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430150867) (lf 7084369478396991160372) (lf 14430150867) (lf 14430150867)) (node (lf 16980549813) (lf 1130512371275055172) (lf 16980549813) (lf 16980549813))) (node (node (lf 18143619768329) (lf 11274838056) (lf 1099008059235991584) (lf 18143619768329)) (node (lf 106115288719513) (lf 116558702215196) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056413) (lf 1062934733338279944) (lf 2056413) (lf 2056413)) (node (lf 2089087) (lf 1130538762775740532) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617319431) (lf 3424565) (lf 7305577262904345001996) (lf 2617319431)) (node (lf 88859811084653856798556166) (lf 918841538447507508) (lf 1153030369411907652) (lf 88859811084653856798556166)) (node (lf 614467) (lf 139650057355316) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 1071941933398343700) (lf 1876069) (lf 1876069))) (node (node (lf 112709673787531) (lf 3211625) (lf 1153003977911222292) (lf 112709673787531)) (node (lf 7315234829) (lf 6198790635077291409424) (lf 7315234829) (lf 7315234829)) (node (lf 112713566560397) (lf 8265060171711282511912) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413930598604) (lf 1044925283906158628) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 29139004465171) (lf 819738699561877528) (lf 1153051257046138902) (lf 29139004465171)) (node (lf 9002857885867424759956) (lf 105563317338136) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308438262509764628) (lf 7896071254737473241142) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 17114783959) (lf 1130517868967493702) (lf 17114783959) (lf 17114783959))) (node (node (lf 12416393367) (lf 589891) (lf 8560118002699601379364) (lf 12416393367)) (node (lf 499739) (lf 963856087935975452) (lf 499739) (lf 499739)) (node (lf 6510321693) (lf 137998104789004) (lf 6510321693) (lf 6510321693)) (node (lf 141304358772929) (lf 9002677715489687502856) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 13355901063) (lf 3195205) (lf 8707745985290935238668) (lf 13355901063)) (node (lf 1384489) (lf 918841539252813888) (lf 8707800060372300988486) (lf 1384489)) (node (lf 1026937276495052932) (lf 13690830920) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906676901) (lf 1130517865746268182) (lf 15906676901) (lf 15906676901))) (node (node (lf 96216999387271) (lf 3375485) (lf 9002749779680795328532) (lf 96216999387271)) (node (lf 1071961176664260750) (lf 95667175669776) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5436399631) (lf 864791188308672556) (lf 5436399631) (lf 5436399631)) (node (lf 1144045712696983726) (lf 936839992360697894) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 99516071190661) (lf 1135014318682636312) (lf 1044926379994693664) (lf 99516071190661)) (node (lf 135802505339063) (lf 819738698689380376) (lf 135802505339063) (lf 135802505339063)) (node (lf 12617996332616565440534) (lf 9298167931624653324364) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2023657) (lf 1130534362313244752) (lf 2023657) (lf 2023657))) (node (node (lf 51129237020685) (lf 17047249022) (lf 1153035864822644772) (lf 51129237020685)) (node (lf 2056371) (lf 1008892084880998428) (lf 2056371) (lf 2056371)) (node (lf 16980353181) (lf 1107970729880502284) (lf 16980353181) (lf 16980353181)) (node (lf 3482023) (lf 1062924286098145288) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 286725) (lf 3227913) (lf 6789140484234552836104) (lf 286725)) (node (lf 846763051944411276) (lf 810740302842593320) (lf 9003074047650059616292) (lf 846763051944411276)) (node (lf 1548349) (lf 9298113862040845713436) (lf 1548349) (lf 1548349)) (node (lf 778327) (lf 1130484879860072462) (lf 778327) (lf 778327))) (node (node (lf 40133852274697) (lf 3162439) (lf 8707908114877520871436) (lf 40133852274697)) (node (lf 3825541159) (lf 963875879145463872) (lf 8707908146763358076998) (lf 3825541159)) (node (lf 4899528711) (lf 138552156323916) (lf 4899528711) (lf 4899528711)) (node (lf 1892455) (lf 1130534358420930582) (lf 1892455) (lf 1892455))) (node (node (lf 95667176464518) (lf 3506557) (lf 7674674278363839266836) (lf 95667176464518)) (node (lf 3154485265) (lf 112159850332176) (lf 3154485265) (lf 3154485265)) (node (lf 12322920488879407054918) (lf 105557948629036) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 7449976937) (lf 1130533259983028262) (lf 7449976937) (lf 7449976937))) (node (node (lf 7822122132367603810436) (lf 756694358065217564) (lf 891813885987192864) (lf 7822122132367603810436)) (node (lf 7010591510958326464662) (lf 8264925054926368129048) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967038151) (lf 16844587035) (lf 14967038151) (lf 14967038151)) (node (lf 17248985273) (lf 140754334384208) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 1335443) (lf 3277079) (lf 7674728314962298044424) (lf 1335443)) (node (lf 10625756967207516176400) (lf 105557613084716) (lf 9003074048749571244070) (lf 10625756967207516176400)) (node (lf 16980091037) (lf 12080021548) (lf 16980091037) (lf 16980091037)) (node (lf 17248821471) (lf 1044920335231418382) (lf 17248821471) (lf 17248821471))) (node (node (lf 6198790635083801870468) (lf 3391829) (lf 140747018076174) (lf 6198790635083801870468)) (node (lf 101716168335525) (lf 139646433034307) (lf 9076861061328427384936) (lf 101716168335525)) (node (lf 44535120437257) (lf 954855485616783400) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781959) (lf 138001997414432) (lf 16577781959) (lf 16577781959))) (node (node (lf 2214731789) (lf 89619861700624) (lf 1153051256911921172) (lf 2214731789)) (node (lf 11215908652483279650832) (lf 954842291477250064) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 6510223437) (lf 1144052852273938476) (lf 6510223437) (lf 6510223437)) (node (lf 68727329415253) (lf 1062950677531951160) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 118209782145159) (lf 918841536836894748) (lf 1107994367903711264) (lf 118209782145159)) (node (lf 35737953443865) (lf 7896125281440327368728) (lf 35737953443865) (lf 35737953443865)) (node (lf 123159665344664) (lf 1130494775062216712) (lf 123159665344664) (lf 123159665344664)) (node (lf 2072701) (lf 1108015261108060268) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11074084997) (lf 3260709) (lf 9003056017858387312648) (lf 11074084997)) (node (lf 125906229469349) (lf 878307492130979886) (lf 8707908139066776682552) (lf 125906229469349)) (node (lf 11806208975238779568160) (lf 117659421818926) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876131) (lf 828747553519894548) (lf 1876131) (lf 1876131))) (node (node (lf 24740957888523) (lf 3408225) (lf 1153049057485979662) (lf 24740957888523)) (node (lf 3154485291) (lf 1135023667417153620) (lf 3154485291) (lf 3154485291)) (node (lf 51132458639373) (lf 819747495990444072) (lf 51132458639373) (lf 51132458639373)) (node (lf 15772246187) (lf 1130494776941264932) (lf 15772246187) (lf 15772246187))) (node (node (lf 1543675923) (lf 1143993478645571600) (lf 8707745990788493377558) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 7084252369413516525592) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 8265006135112823734324) (lf 1744981) (lf 1744981)) (node (lf 9298262528114529304756) (lf 1062957274601717828) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 31337759285257) (lf 1597484) (lf 1108019656671526944) (lf 31337759285257)) (node (lf 106115288703145) (lf 756690502258327580) (lf 106115288703145) (lf 106115288703145)) (node (lf 1826971) (lf 1130537656016338952) (lf 1826971) (lf 1826971)) (node (lf 141304358953199) (lf 6051171642093026263048) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 2617434119) (lf 3391803) (lf 1044912086343483404) (lf 2617434119)) (node (lf 127005338443943) (lf 1008905283517022260) (lf 9076734940747651481668) (lf 127005338443943)) (node (lf 1728707) (lf 117659958689846) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 85222217744406) (lf 7315693637) (lf 7315693637))) (node (node (lf 112710479093893) (lf 3482023) (lf 936830091722489876) (lf 112710479093893)) (node (lf 3154436111) (lf 7084234350616960499728) (lf 3154436111) (lf 3154436111)) (node (lf 121510062301325) (lf 864786790262095916) (lf 121510062301325) (lf 121510062301325)) (node (lf 138554371768524) (lf 1130537657895387172) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 46732801155093) (lf 107212584845336) (lf 891802890870751264) (lf 46732801155093)) (node (lf 31339772796967) (lf 123155503644696) (lf 31339772796967) (lf 31339772796967)) (node (lf 14295802005) (lf 7822338327135587500096) (lf 14295802005) (lf 14295802005)) (node (lf 140204310421687) (lf 1130534361642156102) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 828746454143238280) (lf 14227767363) (lf 8707745998485074772004) (lf 828746454143238280)) (node (lf 1564861) (lf 7896017197248293535772) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 882790748511567884) (lf 6241755165) (lf 6241755165)) (node (lf 1157564759124213952) (lf 7674521149379438624776) (lf 1157564759124213952) (lf 1157564759124213952))))) (node (node (node (node (lf 1106053) (lf 3457291) (lf 9002749773083725561864) (lf 1106053)) (node (lf 8117414155484147122316) (lf 963862690173468712) (lf 8560118003799113007142) (lf 8117414155484147122316)) (node (lf 8389140541) (lf 11274649640) (lf 8389140541) (lf 8389140541)) (node (lf 17114603743) (lf 137998239006734) (lf 17114603743) (lf 17114603743))) (node (node (lf 79791760533807327459983364) (lf 3457353) (lf 1153051256375050252) (lf 79791760533807327459983364)) (node (lf 57728185999399) (lf 1135014321366990912) (lf 8781713137456840015942) (lf 57728185999399)) (node (lf 126458200121538) (lf 138552693194836) (lf 126458200121538) (lf 126458200121538)) (node (lf 7449927751) (lf 140754333909014) (lf 7449927751) (lf 7449927751))) (node (node (lf 18143082831885) (lf 3408255) (lf 8560172037099036901396) (lf 18143082831885)) (node (lf 385065) (lf 138548129792016) (lf 385065) (lf 385065)) (node (lf 5436448841) (lf 1144019866924613676) (lf 5436448841) (lf 5436448841)) (node (lf 909393) (lf 1107976778201088038) (lf 909393) (lf 909393))) (node (node (lf 7822230220957885309060) (lf 878297595318222876) (lf 1107986671322202144) (lf 7822230220957885309060)) (node (lf 9076653869361651826838) (lf 810731500642664472) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577650839) (lf 135250333098102) (lf 16577650839) (lf 16577650839)) (node (lf 2105577) (lf 1130534363923857512) (lf 2105577) (lf 2105577)))) (node (node (node (lf 872488965) (lf 3375389) (lf 1153029265873731592) (lf 872488965)) (node (lf 1351843) (lf 112161125400620) (lf 7674728341350577111096) (lf 1351843)) (node (lf 4228309039) (lf 13690830892) (lf 4228309039) (lf 4228309039)) (node (lf 1153045214564942032) (lf 1130534357884059662) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 756688309946753158) (lf 3408215) (lf 7674584203072756809742) (lf 756688309946753158)) (node (lf 128105521160359) (lf 963882476215304259) (lf 1153052362329145452) (lf 128105521160359)) (node (lf 12101532526851584983048) (lf 6641611585233067819048) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1908841) (lf 138004279394336) (lf 1908841) (lf 1908841))) (node (node (lf 5435957257) (lf 878297594512916496) (lf 891795194289324054) (lf 5435957257)) (node (lf 16308936883) (lf 7527055287578597376016) (lf 16308936883) (lf 16308936883)) (node (lf 6510223377) (lf 7896026214343152943150) (lf 6510223377) (lf 6510223377)) (node (lf 13724936101521842143284) (lf 1130537659237564472) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 7896026202252887867526) (lf 963877533110681628) (lf 1071971067906097184) (lf 7896026202252887867526)) (node (lf 11511056563710617518104) (lf 10469343260) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 761883) (lf 1130511267736879112) (lf 761883) (lf 761883)) (node (lf 114852565098911132447113276) (lf 140754334613612) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13221601413) (lf 3211559) (lf 9003074032256896827400) (lf 13221601413)) (node (lf 1026919682362613922) (lf 954870335063883822) (lf 1153052358839484472) (lf 1026919682362613922)) (node (lf 1153027620231151800) (lf 100067638165556) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892515) (lf 891797948303196180) (lf 1892515) (lf 1892515))) (node (node (lf 42334217707533) (lf 3514795) (lf 675621310113693716) (lf 42334217707533)) (node (lf 15772016811) (lf 1135024762163740739) (lf 15772016811) (lf 15772016811)) (node (lf 100344827885064449117683724) (lf 864783492264230952) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8389501029) (lf 1130511269615927332) (lf 8389501029) (lf 8389501029))) (node (node (lf 14161191059) (lf 10201096216) (lf 8707754997987748134934) (lf 14161191059)) (node (lf 101716973625493) (lf 8264843990133075312664) (lf 101716973625493) (lf 101716973625493)) (node (lf 51132995510293) (lf 9298077846437966217268) (lf 51132995510293) (lf 51132995510293)) (node (lf 13798732086116386390102) (lf 1098986071620747332) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 10330428900450345598984) (lf 12080144436) (lf 7674593222366639472676) (lf 10330428900450345598984)) (node (lf 12416622761) (lf 7527028272577902870556) (lf 12416622761) (lf 12416622761)) (node (lf 2056395) (lf 140754333794312) (lf 2056395) (lf 2056395)) (node (lf 9445881521099197104318) (lf 6051198663690790535176) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 10134560903) (lf 3350935) (lf 140746883858444) (lf 10134560903)) (node (lf 100617059360903) (lf 1144013272338382900) (lf 9076843027138708570180) (lf 100617059360903)) (node (lf 97926681079912863791333380) (lf 12885491776) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 828747553654112278) (lf 6778560549) (lf 6778560549))) (node (node (lf 918820095555379338) (lf 3162487) (lf 1098959680723746836) (lf 918820095555379338)) (node (lf 34637770711055) (lf 702640709660016656) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898132676) (lf 864790088797028396) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735087) (lf 140754334023716) (lf 8523735087) (lf 8523735087))) (node (node (lf 86321931657363) (lf 954852741401444376) (lf 1071946878649925664) (lf 86321931657363)) (node (lf 65424767508519) (lf 6641584554839210524696) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761367) (lf 8265096213702441074752) (lf 1761367) (lf 1761367)) (node (lf 9372058511608756486326) (lf 140750777180230) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1269907) (lf 15033720928) (lf 9002902910864219226148) (lf 1269907)) (node (lf 2056381) (lf 7527136358968959959068) (lf 2056381) (lf 2056381)) (node (lf 16980386013) (lf 936833944040112140) (lf 16980386013) (lf 16980386013)) (node (lf 3219847) (lf 1153003977105915912) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 3195149) (lf 8707610875103090622472) (lf 1597573)) (node (lf 35736342732817) (lf 95668450738220) (lf 8560172046994641551398) (lf 35736342732817)) (node (lf 4094009373) (lf 11274879016) (lf 4094009373) (lf 4094009373)) (node (lf 53332555735073) (lf 828747553117241358) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 79791760605869320014209028) (lf 3457357) (lf 6051207674188580175886) (lf 79791760605869320014209028)) (node (lf 7046766629) (lf 116559171977288) (lf 8707908152260916215888) (lf 7046766629)) (node (lf 1035945575395639430) (lf 138553498501216) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6912794663) (lf 91269867290656) (lf 6912794663) (lf 6912794663))) (node (node (lf 1140973577) (lf 3539327) (lf 8560181044298291658772) (lf 1140973577)) (node (lf 4362444841) (lf 756683907067609104) (lf 4362444841) (lf 4362444841)) (node (lf 6510223433) (lf 963882476215304236) (lf 6510223433) (lf 6510223433)) (node (lf 7986913395) (lf 882806692436803640) (lf 7986913395) (lf 7986913395))) (node (node (lf 10256632912558071889926) (lf 878301993364799516) (lf 1044942872669356064) (lf 10256632912558071889926)) (node (lf 31339772813353) (lf 9297978751853001097240) (lf 31339772813353) (lf 31339772813353)) (node (lf 1761493) (lf 698139315229851656) (lf 1761493) (lf 1761493)) (node (lf 1153056760913526968) (lf 1130538761970434152) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 1409392645) (lf 3490077) (lf 1153030365385375752) (lf 1409392645)) (node (lf 1351717) (lf 123156241842220) (lf 1153029269094957112) (lf 1351717)) (node (lf 12953575599) (lf 16912449580) (lf 12953575599) (lf 12953575599)) (node (lf 827427) (lf 698140415546802196) (lf 827427) (lf 827427))) (node (node (lf 80396297311661228071944203) (lf 3359067) (lf 9076536752677232869390) (lf 80396297311661228071944203)) (node (lf 128104447385737) (lf 1135019264605519939) (lf 128104447385737) (lf 128104447385737)) (node (lf 614411) (lf 8264925063722461151272) (lf 614411) (lf 614411)) (node (lf 15638241449) (lf 134150821412896) (lf 15638241449) (lf 15638241449))) (node (node (lf 114908697043081) (lf 864770297789153296) (lf 1107967979624333334) (lf 114908697043081)) (node (lf 1482805) (lf 8265006115321614434320) (lf 1482805) (lf 1482805)) (node (lf 123159329734800) (lf 7896161322331974303790) (lf 123159329734800) (lf 123159329734800)) (node (lf 139104664576181) (lf 891820483057057819) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 18143619768341) (lf 1135014318951071772) (lf 1108013059601661984) (lf 18143619768341)) (node (lf 101717107974297) (lf 105563585773596) (lf 101717107974297) (lf 101717107974297)) (node (lf 104576584825608356753915930) (lf 1130517864806744072) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9445872513900345000124) (lf 1130538762373087342) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1105927) (lf 3326247) (lf 639588115048153100) (lf 1105927)) (node (lf 1368103) (lf 98966985834548) (lf 8781541999571487998020) (lf 1368103)) (node (lf 1597507) (lf 117659824472116) (lf 1597507) (lf 1597507)) (node (lf 1990851) (lf 1044920335634071572) (lf 1990851) (lf 1990851))) (node (node (lf 81000834017446539126980612) (lf 3309923) (lf 7305586274501646270484) (lf 81000834017446539126980612)) (node (lf 4094009381) (lf 1144052856904466556) (lf 4094009381) (lf 4094009381)) (node (lf 114912724082885) (lf 918826688061177896) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792233005) (lf 936838892849070116) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1220629) (lf 107212584615960) (lf 1153035863883120662) (lf 1220629)) (node (lf 134702322458773) (lf 95667712540696) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308438262509879316) (lf 864791188845625398) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577880279) (lf 140750642962500) (lf 16577880279) (lf 16577880279))) (node (node (lf 10268893333) (lf 12886237248) (lf 1153012775078117412) (lf 10268893333)) (node (lf 12953526425) (lf 819740897712635932) (lf 12953526425) (lf 12953526425)) (node (lf 6510321749) (lf 698140415009931276) (lf 6510321749) (lf 6510321749)) (node (lf 141304359002305) (lf 7674512142180183867400) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 11208351879) (lf 3522881) (lf 7674584201973245181964) (lf 11208351879)) (node (lf 8486285992611741450374) (lf 1135007169977540662) (lf 1153051260133146692) (lf 8486285992611741450374)) (node (lf 1026937276964839618) (lf 123158187999296) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15638241445) (lf 891797948437413910) (lf 15638241445) (lf 15638241445))) (node (node (lf 3154255887) (lf 3449251) (lf 7305649324896429572116) (lf 3154255887)) (node (lf 855780147877691534) (lf 8264843985735028801552) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8707854107422429315212) (lf 963869282075574316) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203773485231) (lf 1130511269750145062) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 86321931657349) (lf 1008895936929988632) (lf 882796790993436704) (lf 86321931657349)) (node (lf 65424633159703) (lf 8264898033328603856920) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232641372183) (lf 9298167925027583557696) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577896633) (lf 1062963871671484496) (lf 16577896633) (lf 16577896633))) (node (node (lf 33537319477261) (lf 16912449603) (lf 8781587017975575740452) (lf 33537319477261)) (node (lf 2056383) (lf 9298023790048298139676) (lf 2056383) (lf 2056383)) (node (lf 14832803997) (lf 1071941932861472780) (lf 14832803997) (lf 14832803997)) (node (lf 3350935) (lf 891787497707929608) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3162383) (lf 7674674271766769500168) (lf 1597575)) (node (lf 53328528744465) (lf 107214463729708) (lf 8560226090190170095654) (lf 53328528744465)) (node (lf 12953559197) (lf 123156577386536) (lf 12953559197) (lf 12953559197)) (node (lf 12986944728738600452128) (lf 891797947900542990) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 84122371432581) (lf 3408207) (lf 936826793187606542) (lf 84122371432581)) (node (lf 3825541129) (lf 117660831105096) (lf 1153049061915164752) (lf 3825541129)) (node (lf 57729796874311) (lf 810740295393443880) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 107756703186971) (lf 15638257831) (lf 15638257831))) (node (node (lf 5435957263) (lf 734172510832263184) (lf 8707800032884510294036) (lf 5435957263)) (node (lf 368657) (lf 819734300642869264) (lf 368657) (lf 368657)) (node (lf 6510223377) (lf 963886874261880876) (lf 6510223377) (lf 6510223377)) (node (lf 16577880275) (lf 936849887965347896) (lf 16577880275) (lf 16577880275))) (node (node (lf 118207768879251) (lf 89620667236380) (lf 936857579513495584) (lf 118207768879251)) (node (lf 31339772715033) (lf 8265006119719660945432) (lf 31339772715033) (lf 31339772715033)) (node (lf 1843413) (lf 85221278220296) (lf 1843413) (lf 1843413)) (node (lf 2072827) (lf 1130534364192292972) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4630683653) (lf 3277089) (lf 9002947931467330224136) (lf 4630683653)) (node (lf 88255274378863047984037892) (lf 139648916504620) (lf 1153030368606601272) (lf 88255274378863047984037892)) (node (lf 17114325167) (lf 105564793733166) (lf 17114325167) (lf 17114325167)) (node (lf 1892581) (lf 738675560972320788) (lf 1892581) (lf 1892581))) (node (node (lf 13624270987) (lf 3490139) (lf 1153030365788028942) (lf 13624270987)) (node (lf 1044928033423917192) (lf 963886874261880899) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1679437) (lf 810740296735686696) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 138005219033120) (lf 16040960235) (lf 16040960235))) (node (node (lf 114358941237388) (lf 963849490866397200) (lf 1153022669743390742) (lf 114358941237388)) (node (lf 64325255864357) (lf 85772107743256) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309215443) (lf 7527091336166825705524) (lf 16309215443) (lf 16309215443)) (node (lf 16443547829) (lf 936856485035114564) (lf 16443547829) (lf 16443547829))) (node (node (lf 31338296188951) (lf 13087604776) (lf 1108015258624950304) (lf 31338296188951)) (node (lf 12953526455) (lf 117658213859356) (lf 12953526455) (lf 12953526455)) (node (lf 1810587) (lf 1130533257969762312) (lf 1810587) (lf 1810587)) (node (lf 14093884496544902529118) (lf 140753864188020) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4764803079) (lf 3424567) (lf 738667307118886924) (lf 4764803079)) (node (lf 88859811120682653817520134) (lf 954862087988478004) (lf 8560226106682844512324) (lf 88859811120682653817520134)) (node (lf 680003) (lf 105565330604086) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 1098963531162615828) (lf 7315726437) (lf 7315726437))) (node (node (lf 112710479093899) (lf 3260777) (lf 738671705165398036) (lf 112710479093899)) (node (lf 59926403915789) (lf 684626311150501904) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871693) (lf 9298077839840896450600) (lf 130305886871693) (lf 130305886871693)) (node (lf 138554371817700) (lf 1130531060825522212) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 46731190509587) (lf 864774695835664408) (lf 1153052356557783062) (lf 46731190509587)) (node (lf 9002839869819446395028) (lf 10201137176) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916741) (lf 8265006136212335362102) (lf 14295916741) (lf 14295916741)) (node (lf 17114783927) (lf 1044943975603830854) (lf 17114783927) (lf 17114783927))) (node (node (lf 101715094446217) (lf 1597512) (lf 8707691955289546227748) (lf 101715094446217)) (node (lf 1007677) (lf 1134992876326191132) (lf 1007677) (lf 1007677)) (node (lf 6241820749) (lf 738675560435449868) (lf 6241820749) (lf 6241820749)) (node (lf 17249050849) (lf 1153002877594271752) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13356032135) (lf 3227973) (lf 8707754992490189996044) (lf 13356032135)) (node (lf 2751782949) (lf 954868685058244672) (lf 8781587036667273412678) (lf 2751782949)) (node (lf 8412670172895966150788) (lf 16912449608) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547845) (lf 1044920335768289302) (lf 16443547845) (lf 16443547845))) (node (node (lf 783705509597364358) (lf 3391869) (lf 1153011674492731412) (lf 783705509597364358)) (node (lf 1071961176664227982) (lf 98965710602256) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7449747471) (lf 954863182198259756) (lf 7449747471) (lf 7449747471)) (node (lf 131407344877742) (lf 1130517866820010022) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 99516339626117) (lf 1143997876692082712) (lf 1062940778772611104) (lf 99516339626117)) (node (lf 101717107859607) (lf 864774695634173976) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104422856248672278) (lf 9372081008709192351820) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577798329) (lf 1098992668690514000) (lf 16577798329) (lf 16577798329))) (node (node (lf 85837127537679366701088780) (lf 92369915838504) (lf 8707908128071660404772) (lf 85837127537679366701088780)) (node (lf 1400987) (lf 7822338307344378200092) (lf 1400987) (lf 1400987)) (node (lf 1826911) (lf 1130538755796418572) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 1098953083653980168) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548871) (lf 3260681) (lf 7674584199774221926408) (lf 548871)) (node (lf 990878240020267148) (lf 92369916067880) (lf 9076861023945032040484) (lf 990878240020267148)) (node (lf 4362575925) (lf 9298122869240100470812) (lf 4362575925) (lf 4362575925)) (node (lf 8523604055) (lf 698140415144149006) (lf 8523604055) (lf 8523604055))) (node (node (lf 40134926016521) (lf 3211591) (lf 1153049057351761932) (lf 40134926016521)) (node (lf 2751782921) (lf 1008911880586788928) (lf 8781695123058330501190) (lf 2751782921)) (node (lf 6912925767) (lf 139651667968076) (lf 6912925767) (lf 6912925767)) (node (lf 7986815079) (lf 1098963531296833558) (lf 7986815079) (lf 7986815079))) (node (node (lf 95667109314694) (lf 3539325) (lf 8707691946493453205524) (lf 95667109314694)) (node (lf 385069) (lf 116557896908816) (lf 385069) (lf 385069)) (node (lf 12322920488879407054862) (lf 918839882200645676) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 7449976913) (lf 1071947981182058534) (lf 7449976913) (lf 7449976913))) (node (node (lf 7822230220957885309074) (lf 878294296783290396) (lf 936849882931986464) (lf 7822230220957885309074)) (node (lf 9076653869361651925158) (lf 9297942723055982067736) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967038103) (lf 129752774959212) (lf 14967038103) (lf 14967038103)) (node (lf 2007273) (lf 1062977065811017832) (lf 2007273) (lf 2007273)))) (node (node (node (lf 1597587) (lf 3293463) (lf 8707745983091911983112) (lf 1597587)) (node (lf 303139) (lf 107215269134380) (lf 9076861025044543668262) (lf 303139)) (node (lf 4362592311) (lf 12214255660) (lf 4362592311) (lf 4362592311)) (node (lf 15101305041) (lf 1130531059349127182) (lf 15101305041) (lf 15101305041))) (node (node (lf 684626317392527492) (lf 3424597) (lf 6125057700878335901710) (lf 684626317392527492)) (node (lf 92919941079177) (lf 139651063988296) (lf 1153051262549065832) (lf 92919941079177)) (node (lf 57729259970569) (lf 963862685005742120) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 114359611818016) (lf 16577781927) (lf 16577781927))) (node (node (lf 5435957261) (lf 79169333854224) (lf 1153052356423565332) (lf 5435957261)) (node (lf 3691421747) (lf 1143993478645383184) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395921) (lf 7822230230848925761582) (lf 53331750395921) (lf 53331750395921)) (node (lf 68727329169461) (lf 1071957876786708536) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 819738705199775878) (lf 954852741669879836) (lf 140750776483872) (lf 819738705199775878)) (node (lf 94298575369917379513745432) (lf 9298077831044803428376) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 778333) (lf 828747552714588168) (lf 778333) (lf 778333)) (node (lf 14020088513050675347548) (lf 1108015258960576620) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13221568645) (lf 3309861) (lf 9076842994153359736840) (lf 13221568645)) (node (lf 125905424130181) (lf 95668450951214) (lf 8781713129760258621496) (lf 125905424130181)) (node (lf 141300197728441) (lf 123156980039726) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925351) (lf 1130504671472320532) (lf 1925351) (lf 1925351))) (node (node (lf 42333143932939) (lf 3440993) (lf 8781713106670514438158) (lf 42333143932939)) (node (lf 3154468875) (lf 1144030864524427348) (lf 3154468875) (lf 3154468875)) (node (lf 59928551661581) (lf 7822239234749645635624) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 828752501791981604) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3422740499) (lf 734172511369134104) (lf 1153029266813255702) (lf 3422740499)) (node (lf 93091568025198314593337364) (lf 702645109585575960) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135158341) (lf 9298023803242437673012) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023543) (lf 1130533261996294212) (lf 2023543) (lf 2023543))) (node (node (lf 31338296188937) (lf 11678277678) (lf 140753863868448) (lf 31338296188937)) (node (lf 106115288703129) (lf 6420223628153316507676) (lf 106115288703129) (lf 106115288703129)) (node (lf 1728715) (lf 1107970729612066824) (lf 1728715) (lf 1728715)) (node (lf 9445881521099734106334) (lf 8559928836122088685576) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4764917767) (lf 3473723) (lf 1062926485121400844) (lf 4764917767)) (node (lf 100616656707719) (lf 1008905279020490804) (lf 1153035866970128452) (lf 100616656707719)) (node (lf 1613893) (lf 123157516910646) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 738675561106538518) (lf 7315693605) (lf 7315693605))) (node (node (lf 702640716170477700) (lf 3178869) (lf 1044916484389994516) (lf 702640716170477700)) (node (lf 7449468967) (lf 7822104113566684741648) (lf 7449468967) (lf 7449468967)) (node (lf 130306155323533) (lf 1008901980485435436) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 1107975678689460260) (lf 1957999) (lf 1957999))) (node (node (lf 46731190509573) (lf 918823944382414872) (lf 936838887815544864) (lf 46731190509573)) (node (lf 65424767508531) (lf 138548666662936) (lf 65424767508531) (lf 65424767508531)) (node (lf 16443416725) (lf 7896125303430559924288) (lf 16443416725) (lf 16443416725)) (node (lf 135805995245751) (lf 1098987171132375110) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1269787) (lf 14228676692) (lf 7674737337554715590692) (lf 1269787)) (node (lf 1548467) (lf 9297969746852769595420) (lf 1548467) (lf 1548467)) (node (lf 8389369885) (lf 1130511268005314572) (lf 8389369885) (lf 8389369885)) (node (lf 3162371) (lf 8559964864919107715080) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138821) (lf 3490059) (lf 1153011673687425032) (lf 1138821)) (node (lf 18143888220177) (lf 1008898686447255592) (lf 8707691956389057855526) (lf 18143888220177)) (node (lf 4094074925) (lf 95668786282536) (lf 4094074925) (lf 4094074925)) (node (lf 17114587351) (lf 738675560569667598) (lf 17114587351) (lf 17114587351))) (node (node (lf 79791760605864921497911300) (lf 3375437) (lf 1153052355886694412) (lf 79791760605864921497911300)) (node (lf 57727112241161) (lf 1144019866924638272) (lf 9076861042636729712710) (lf 57727112241161)) (node (lf 117661100425350) (lf 139652204838996) (lf 117661100425350) (lf 117661100425350)) (node (lf 7449927719) (lf 90162369658907) (lf 7449927719) (lf 7449927719))) (node (node (lf 1140973581) (lf 3441023) (lf 8707745989688981749780) (lf 1140973581)) (node (lf 4362461201) (lf 139647641436176) (lf 4362461201) (lf 4362461201)) (node (lf 6510223437) (lf 112155286896684) (lf 6510223437) (lf 6510223437)) (node (lf 893033) (lf 1130538757541249062) (lf 893033) (lf 893033))) (node (node (lf 1237015) (lf 810737553593761820) (lf 140749836845088) (lf 1237015)) (node (lf 9076653868811560468630) (lf 7527082313574408159256) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116066455) (lf 698134917183275016) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248886969) (lf 1099005862830047336) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 1409359877) (lf 3391773) (lf 7674737322161552801800) (lf 1409359877)) (node (lf 1368227) (lf 112163272884268) (lf 8560172056890246201400) (lf 1368227)) (node (lf 8523341879) (lf 14227767340) (lf 8523341879) (lf 8523341879)) (node (lf 843877) (lf 1107970730014720014) (lf 843877) (lf 843877))) (node (node (lf 756688309946753156) (lf 3424599) (lf 8560027918612425900046) (lf 756688309946753156)) (node (lf 128104447402121) (lf 1008918477656555596) (lf 9076897092324469669996) (lf 128104447402121)) (node (lf 12101532530700077006856) (lf 6715398561528040243240) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7047028777) (lf 129752774836256) (lf 7047028777) (lf 7047028777))) (node (node (lf 79724190736521) (lf 810737552788455440) (lf 936831191234117654) (lf 79724190736521)) (node (lf 12282388627) (lf 819734301850910736) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556881) (lf 7822284274044454305838) (lf 123709085556881) (lf 123709085556881)) (node (lf 16980549875) (lf 1130538758749208632) (lf 16980549875) (lf 16980549875))) (node (node (lf 963870386017198214) (lf 1008895937198424092) (lf 1107999865461932064) (lf 963870386017198214)) (node (lf 11511056563710483300376) (lf 95667980976156) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 778323) (lf 891797947497889800) (lf 778323) (lf 778323)) (node (lf 141304224719085) (lf 1099009161364930670) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11074183301) (lf 3227943) (lf 9076861008551869251592) (lf 11074183301)) (node (lf 1026913085091496068) (lf 1144021519413788718) (lf 7674737355146901635140) (lf 1026913085091496068)) (node (lf 140750441922748) (lf 105565196386356) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990891) (lf 1130512368053829652) (lf 1990891) (lf 1990891))) (node (node (lf 42334217805837) (lf 3539297) (lf 6124994653782087483412) (lf 42334217805837)) (node (lf 1053937981793255562) (lf 1135024766928781398) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 100344827939109294114947084) (lf 7527136365566029725736) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389501005) (lf 891802896575283236) (lf 8389501005) (lf 8389501005))) (node (node (lf 12013723795) (lf 13087473688) (lf 1153030366324899862) (lf 12013723795)) (node (lf 134702591025317) (lf 9297861658262689251352) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135043605) (lf 7896161325630509187124) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798732086116386390070) (lf 1130537660042870852) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 10330428900450345582600) (lf 13087703092) (lf 8560036937906308562980) (lf 10330428900450345582600)) (node (lf 12416622745) (lf 7822176177757792567324) (lf 12416622745) (lf 12416622745)) (node (lf 1663131) (lf 698136016963354636) (lf 1663131) (lf 1663131)) (node (lf 9408965512754617893054) (lf 6789068426640514777096) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11208302727) (lf 3375425) (lf 6789140486433576091660) (lf 11208302727)) (node (lf 127005875364007) (lf 107214598111286) (lf 1153049061109858372) (lf 127005875364007)) (node (lf 97926681115941660810297348) (lf 112163071557696) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 1130504671606538262) (lf 15906709733) (lf 15906709733))) (node (node (lf 918820095354028164) (lf 3252619) (lf 1107966880112705556) (lf 918820095354028164)) (node (lf 61026049777679) (lf 6641530507245635469328) (lf 61026049777679) (lf 61026049777679)) (node (lf 8117504253868195217548) (lf 98960878764076) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909359) (lf 828753601303609382) (lf 909359) (lf 909359))) (node (node (lf 99516071190675) (lf 954870333587488792) (lf 1098968476816801824) (lf 99516071190675)) (node (lf 65424767508503) (lf 6715371531134182948888) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426781003847) (lf 9298113881832055013440) (lf 65426781003847) (lf 65426781003847)) (node (lf 17249001717) (lf 140754334302278) (lf 17249001717) (lf 17249001717))) (node (node (lf 1269899) (lf 15033172035) (lf 1153030367264423972) (lf 1269899)) (node (lf 1564851) (lf 7822284264148849655836) (lf 1564851) (lf 1564851)) (node (lf 15101304989) (lf 1044920335097200652) (lf 15101304989) (lf 15101304989)) (node (lf 3227907) (lf 738665108095631368) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1138823) (lf 3244301) (lf 9002758780282980319240) (lf 1138823)) (node (lf 53328528777233) (lf 107214061027372) (lf 8707745999584586399782) (lf 53328528777233)) (node (lf 8389107757) (lf 112161460944936) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401457348688) (lf 1130504671069667342) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 84122371432583) (lf 3490125) (lf 738668406630514702) (lf 84122371432583)) (node (lf 31338833158153) (lf 116553870278723) (lf 8781695128555888640080) (lf 31338833158153)) (node (lf 44535120453701) (lf 139653010145376) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040927463) (lf 137999849668640) (lf 16040927463) (lf 16040927463))) (node (node (lf 44531361898505) (lf 123158389325859) (lf 8707754996888236507156) (lf 44531361898505)) (node (lf 368681) (lf 7527028265980833103888) (lf 368681) (lf 368681)) (node (lf 663625) (lf 1008918473160097836) (lf 663625) (lf 663625)) (node (lf 16577896691) (lf 1130511270958104632) (lf 16577896691) (lf 16577896691))) (node (node (lf 84023517546404981246148614) (lf 864780749122306076) (lf 1062957271447273504) (lf 84023517546404981246148614)) (node (lf 31339772813337) (lf 864774696171208728) (lf 31339772813337) (lf 31339772813337)) (node (lf 1843415) (lf 1130484879457419272) (lf 1843415) (lf 1843415)) (node (lf 2056315) (lf 140753058881640) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2483134469) (lf 3522845) (lf 8560226073697495678984) (lf 2483134469)) (node (lf 29140078370853) (lf 123158389325868) (lf 7674737348549831868472) (lf 29140078370853)) (node (lf 17114341567) (lf 17046683692) (lf 17114341567) (lf 17114341567)) (node (lf 843843) (lf 81366008160276) (lf 843843) (lf 843843))) (node (node (lf 9597722763) (lf 3391835) (lf 8707691943194918322190) (lf 9597722763)) (node (lf 128105521160329) (lf 1135019269370642508) (lf 128105521160329) (lf 128105521160329)) (node (lf 15772262603) (lf 9371729708147047514152) (lf 15772262603) (lf 15772262603)) (node (lf 128108541542568) (lf 135247849324571) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 79724123619464) (lf 89619861930000) (lf 140747554947094) (lf 79724123619464)) (node (lf 31339638579221) (lf 9298023783451228373008) (lf 31339638579221) (lf 31339638579221)) (node (lf 15034097808) (lf 9371900848231422787630) (lf 15034097808) (lf 15034097808)) (node (lf 16980549861) (lf 891820488761327684) (lf 16980549861) (lf 16980549861))) (node (node (lf 13745439023113) (lf 1144021518205829148) (lf 140753058463776) (lf 13745439023113)) (node (lf 12416639157) (lf 10469572636) (lf 12416639157) (lf 12416639157)) (node (lf 1827037) (lf 1044920334828765192) (lf 1827037) (lf 1827037)) (node (lf 9445872513899808129212) (lf 140753461534830) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1006706695) (lf 3211569) (lf 666609712812425228) (lf 1006706695)) (node (lf 30239724216359) (lf 107214463893556) (lf 9002902928456405270596) (lf 30239724216359)) (node (lf 565315) (lf 123157382692916) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 1130531059751780372) (lf 1990819) (lf 1990819))) (node (node (lf 81000834017453136398098436) (lf 3342691) (lf 7674521155976508391444) (lf 81000834017453136398098436)) (node (lf 3020201997) (lf 5756068777307456864272) (lf 3020201997) (lf 3020201997)) (node (lf 130306155323595) (lf 954855485617012776) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127639757) (lf 936838890701586468) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 15944596496403) (lf 810737553325326360) (lf 8707908120375079010326) (lf 15944596496403)) (node (lf 6936804533563976614036) (lf 98966247473176) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308434414017740820) (lf 7527136373262611120182) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577880247) (lf 140754334285892) (lf 16577880247) (lf 16577880247))) (node (node (lf 101715094462601) (lf 12885450816) (lf 7305739405685070168100) (lf 101715094462601)) (node (lf 12416524441) (lf 85766739165212) (lf 12416524441) (lf 12416524441)) (node (lf 6510321741) (lf 1130485979237498892) (lf 6510321741) (lf 6510321741)) (node (lf 17249067233) (lf 8559955857719852957704) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 13355835527) (lf 3547567) (lf 8560027917512914272268) (lf 13355835527)) (node (lf 8486322021408760414342) (lf 107215269199936) (lf 1153052359644790852) (lf 8486322021408760414342)) (node (lf 954875284410613892) (lf 138551351017536) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16443613413) (lf 1130512368188047382) (lf 16443613413) (lf 16443613413))) (node (node (lf 9961448974183116652550) (lf 3187075) (lf 7674584206371291693076) (lf 9961448974183116652550)) (node (lf 1071961176664260774) (lf 92368640737296) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8707854109071898083468) (lf 1008905279020367916) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203773452463) (lf 891803996086911014) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516339658901) (lf 1008913529116033048) (lf 891803990382395424) (lf 99516339658901)) (node (lf 93696104730989123407855638) (lf 9297915701458217795608) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426780905495) (lf 9372081002112122585152) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249001705) (lf 1130533262801600592) (lf 17249001705) (lf 17249001705))) (node (node (lf 51129505521677) (lf 16913031292) (lf 9002947946860493013028) (lf 51129505521677)) (node (lf 1466539) (lf 9371810766343270563868) (lf 1466539) (lf 1466539)) (node (lf 16980353229) (lf 1098963530625744908) (lf 16980353229) (lf 16980353229)) (node (lf 3416479) (lf 936823494652723208) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204363) (lf 3244303) (lf 8560117987306438590472) (lf 1204363)) (node (lf 53330676293657) (lf 100066497314860) (lf 8707800042780114944038) (lf 53330676293657)) (node (lf 16980123837) (lf 138549740404776) (lf 16980123837) (lf 16980123837)) (node (lf 1585320401457250336) (lf 1130512367651176462) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 92918464454789) (lf 3457359) (lf 1044913185855111182) (lf 92918464454789)) (node (lf 7046897705) (lf 138549404860488) (lf 8781713142954398154832) (lf 7046897705)) (node (lf 44535120453641) (lf 819747494782402600) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577847527) (lf 107762541953056) (lf 16577847527) (lf 16577847527))) (node (node (lf 18143082815497) (lf 9664225296) (lf 1153035863748902932) (lf 18143082815497)) (node (lf 4362412049) (lf 864770297587662864) (lf 4362412049) (lf 4362412049)) (node (lf 663569) (lf 1144030862041055276) (lf 663569) (lf 663569)) (node (lf 16577880243) (lf 1130517868027969592) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615582834823) (lf 85766739353628) (lf 1044943972181000224) (lf 100615582834823)) (node (lf 35737953542185) (lf 9298023787849274884120) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101239449) (lf 738675560167014408) (lf 15101239449) (lf 15101239449)) (node (lf 2089211) (lf 1099008061853302892) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4630814725) (lf 3178789) (lf 9076734907762302648328) (lf 4630814725)) (node (lf 88255274414891845003001860) (lf 139651063988268) (lf 8560226100085774745656) (lf 88255274414891845003001860)) (node (lf 1581121) (lf 11677532206) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 1130493676355878932) (lf 1925349) (lf 1925349))) (node (node (lf 13624500363) (lf 3539291) (lf 8560226076996030562318) (lf 13624500363)) (node (lf 8560118005452542083208) (lf 963886881576763476) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 42336231399437) (lf 7822230227550390878248) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726091) (lf 17181138976) (lf 15906726091) (lf 15906726091))) (node (node (lf 114358941237384) (lf 1008885487811190800) (lf 7305793441184017317910) (lf 114358941237384)) (node (lf 64325255864341) (lf 6198808653873847435288) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134419) (lf 7822239241346715402292) (lf 14430134419) (lf 14430134419)) (node (lf 16443416757) (lf 1130517868833275972) (lf 16443416757) (lf 16443416757))) (node (node (lf 31337759301641) (lf 360483) (lf 140753326932000) (lf 31337759301641)) (node (lf 101717107875993) (lf 123155772080156) (lf 101717107875993) (lf 101717107875993)) (node (lf 1827027) (lf 1071941932593037320) (lf 1827027) (lf 1827027)) (node (lf 14093884496544902398014) (lf 140754334679156) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1543626759) (lf 3178809) (lf 882782497342226444) (lf 1543626759)) (node (lf 88859811120685952352403462) (lf 954870335466537012) (lf 8707800059272789360708) (lf 88859811120685952352403462)) (node (lf 1614019) (lf 12214403126) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 1130537656821645332) (lf 7852597349) (lf 7852597349))) (node (node (lf 86321394720901) (lf 3309929) (lf 828743699054985236) (lf 86321394720901)) (node (lf 1433647) (lf 6420151563962208682000) (lf 1433647) (lf 1433647)) (node (lf 121510062301381) (lf 9298167911833444024360) (lf 121510062301381) (lf 121510062301381)) (node (lf 130307833233612) (lf 1062939682415673380) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 46732801122323) (lf 878307490654584856) (lf 747687700647411744) (lf 46732801122323)) (node (lf 9002857884217955877012) (lf 112160387203096) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916693) (lf 963870381587365942) (lf 14295916693) (lf 14295916693)) (node (lf 16577781975) (lf 1130531063107223622) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268876937) (lf 13690830915) (lf 7305793448880598712356) (lf 10268876937)) (node (lf 516123) (lf 1144000075715149852) (lf 516123) (lf 516123)) (node (lf 8389369941) (lf 747682759690207244) (lf 8389369941) (lf 8389369941)) (node (lf 17249050817) (lf 675614713043927048) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 7305658333200028598407) (lf 3260741) (lf 8560226075896518934540) (lf 7305658333200028598407)) (node (lf 31338833174565) (lf 954868679756505152) (lf 9002947965552190685254) (lf 31338833174565)) (node (lf 1630279) (lf 17046683720) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 1130531059885998102) (lf 16443547813) (lf 16443547813))) (node (node (lf 79174434898054) (lf 3416479) (lf 9002758786880050085908) (lf 79174434898054)) (node (lf 8781505959233624260750) (lf 100065222246416) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5033746447) (lf 963870381587218476) (lf 5033746447) (lf 5033746447)) (node (lf 139654017663150) (lf 1044926383417786406) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 117108525670533) (lf 1144021517937393688) (lf 1107976775717404704) (lf 117108525670533)) (node (lf 135802102669479) (lf 918817891967926296) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134471) (lf 9371909876321398472788) (lf 14430134471) (lf 14430134471)) (node (lf 2023609) (lf 1130537660848177232) (lf 2023609) (lf 2023609))) (node (node (lf 85837127663781805736280084) (lf 107213658357800) (lf 8781695104366632828964) (lf 85837127663781805736280084)) (node (lf 2056363) (lf 7896125283639350624284) (lf 2056363) (lf 2056363)) (node (lf 6510338135) (lf 140747891376140) (lf 6510338135) (lf 6510338135)) (node (lf 3547567) (lf 1107960283042938888) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155659) (lf 3293449) (lf 8560027915313891016712) (lf 155659)) (node (lf 990895282651873428) (lf 954855490918711336) (lf 1153051257985663012) (lf 990895282651873428)) (node (lf 4362575917) (lf 9371909845535072895004) (lf 4362575917) (lf 4362575917)) (node (lf 1040479) (lf 1130485979371716622) (lf 1040479) (lf 1040479))) (node (node (lf 40134926082057) (lf 3293511) (lf 8781713105571002810380) (lf 40134926082057)) (node (lf 7046766631) (lf 1135012670153392192) (lf 9003056051943247773766) (lf 7046766631)) (node (lf 5839052807) (lf 117661971955796) (lf 5839052807) (lf 5839052807)) (node (lf 7047274567) (lf 1107970730551590934) (lf 7047274567) (lf 7047274567))) (node (node (lf 1187857) (lf 3359103) (lf 7305793440084505690132) (lf 1187857)) (node (lf 4362461225) (lf 117657408552976) (lf 4362461225) (lf 4362461225)) (node (lf 12322920488879407022094) (lf 954868679756480556) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 909421) (lf 1130534359494672422) (lf 909421) (lf 909421))) (node (node (lf 7822230218758660702340) (lf 89620667007004) (lf 1044936275599491104) (lf 7822230218758660702340)) (node (lf 9076653869361651925142) (lf 6715425574329711493144) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577650887) (lf 130852286586990) (lf 16577650887) (lf 16577650887)) (node (lf 16443580601) (lf 1130533264412213352) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 7158066364012550996100) (lf 3326231) (lf 9002893888271801679880) (lf 7158066364012550996100)) (node (lf 319523) (lf 10939334700) (lf 1153051258119880742) (lf 319523)) (node (lf 4362592303) (lf 12885426220) (lf 4362592303) (lf 4362592303)) (node (lf 17248821469) (lf 1062934733740933134) (lf 17248821469) (lf 17248821469))) (node (node (lf 756683911430455428) (lf 3473749) (lf 6789140487533087719438) (lf 756683911430455428)) (node (lf 128104447402149) (lf 954875276826345539) (lf 1153052362060709992) (lf 128104447402149)) (node (lf 57729796874249) (lf 1008898681950535720) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 138002668584992) (lf 15503777959) (lf 15503777959))) (node (node (lf 2214731785) (lf 107212047745040) (lf 828744798566613014) (lf 2214731785)) (node (lf 12282405043) (lf 7084333429808762830864) (lf 12282405043) (lf 12282405043)) (node (lf 6510223433) (lf 7084369475098456277038) (lf 6510223433) (lf 6510223433)) (node (lf 13724936101522781667380) (lf 1130534360702631992) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 963853893275631750) (lf 954870333855924252) (lf 1044949469739221024) (lf 963853893275631750)) (node (lf 11511056563710617616424) (lf 9371864807339775852568) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 761939) (lf 1130504670667014152) (lf 761939) (lf 761939)) (node (lf 14020088513050675216444) (lf 1130538762238869612) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 10000375941) (lf 3326245) (lf 1153049057083326472) (lf 10000375941)) (node (lf 125906229436549) (lf 107214061240366) (lf 9076861034940148318264) (lf 125906229436549)) (node (lf 106115624304824) (lf 138550143057966) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990887) (lf 882790749048438804) (lf 1990887) (lf 1990887))) (node (node (lf 24740957921293) (lf 3473761) (lf 9076861011850404134926) (lf 24740957921293)) (node (lf 7181000715) (lf 1144030862041055299) (lf 7181000715) (lf 7181000715)) (node (lf 100344827939109294114947140) (lf 7896026211044618059816) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 1130504672546062372) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 878287699444989976) (lf 7674737329858134196246) (lf 10134659219)) (node (lf 99517816152213) (lf 7526974227183351070744) (lf 99517816152213) (lf 99517816152213)) (node (lf 46734814781461) (lf 9371810779537410097204) (lf 46734814781461) (lf 46734814781461)) (node (lf 65428660084791) (lf 1071964473856475204) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 10330320810210796666888) (lf 11677491246) (lf 140753998102560) (lf 10330320810210796666888)) (node (lf 12953526453) (lf 6641584557038233780252) (lf 12953526453) (lf 12953526453)) (node (lf 2056403) (lf 1130538755527983112) (lf 2056403) (lf 2056403)) (node (lf 9445881521099734106302) (lf 5534689829625983565832) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4765048839) (lf 3506491) (lf 1071933684510359564) (lf 4765048839)) (node (lf 127005875314855) (lf 1008913530995081268) (lf 8707908145663846449220) (lf 127005875314855)) (node (lf 46734412161093) (lf 138550679928886) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 747682760361295894) (lf 7852564549) (lf 7852564549))) (node (node (lf 7526974222789667537028) (lf 3195253) (lf 1062930883167911956) (lf 7526974222789667537028)) (node (lf 7449468943) (lf 8264825971336519286800) (lf 7449468943) (lf 7449468943)) (node (lf 121509793800333) (lf 1135002771930857516) (lf 121509793800333) (lf 121509793800333)) (node (lf 909415) (lf 1130538757407031332) (lf 909415) (lf 909415))) (node (node (lf 46732801187861) (lf 918817891968114712) (lf 1044925280483049504) (lf 46732801187861)) (node (lf 65425170178103) (lf 139648178307096) (lf 65425170178103) (lf 65425170178103)) (node (lf 134704470204565) (lf 9298077853035035983936) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204310323415) (lf 1107994370387132486) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 237595) (lf 14362001475) (lf 8560181053094384680996) (lf 237595)) (node (lf 1548459) (lf 7084369465202851627036) (lf 1548459) (lf 1548459)) (node (lf 15101305045) (lf 891797947766325260) (lf 15101305045) (lf 15101305045)) (node (lf 3187075) (lf 8707538817509052563464) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 3522827) (lf 6789149491433807593480) (lf 1204357)) (node (lf 35736342732825) (lf 1008913530189774888) (lf 1153022670817132582) (lf 35736342732825)) (node (lf 4094074909) (lf 100066832859176) (lf 4094074909) (lf 4094074909)) (node (lf 139653010940118) (lf 747682759824424974) (lf 139653010940118) (lf 139653010940118))) (node (node (lf 79791760605869319544422404) (lf 3391821) (lf 666610812324053006) (lf 79791760605869319544422404)) (node (lf 3825541157) (lf 112155286896675) (lf 1153051260267364422) (lf 3825541157)) (node (lf 126457193447558) (lf 138552827412566) (lf 126457193447558) (lf 126457193447558)) (node (lf 7986798663) (lf 90170355646496) (lf 7986798663) (lf 7986798663))) (node (node (lf 44531361898509) (lf 3473791) (lf 9076680871163843870740) (lf 44531361898509)) (node (lf 532527) (lf 756683905188560912) (lf 532527) (lf 532527)) (node (lf 663629) (lf 116553870278700) (lf 663629) (lf 663629)) (node (lf 893009) (lf 140748629696550) (lf 893009) (lf 893009))) (node (node (lf 47832447000599) (lf 878300893853155356) (lf 891820483057057824) (lf 47832447000599)) (node (lf 1515577) (lf 7084369463003828371480) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 698136016694919176) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105529) (lf 1130537662458789992) (lf 2105529) (lf 2105529)))) (node (node (node (lf 2483101701) (lf 3440925) (lf 8707754990291166740488) (lf 2483101701)) (node (lf 1400995) (lf 116559171977260) (lf 8707746009480191049784) (lf 1400995)) (node (lf 8523341871) (lf 14362001452) (lf 8523341871) (lf 8523341871)) (node (lf 942181) (lf 1130538755930636302) (lf 942181) (lf 942181))) (node (node (lf 1006739467) (lf 3473751) (lf 8781388847497343172622) (lf 1006739467)) (node (lf 101716168319113) (lf 1008918473160097859) (lf 1153056760375722092) (lf 101716168319113)) (node (lf 630859) (lf 783718698971414568) (lf 630859) (lf 630859)) (node (lf 13282128667113555558440) (lf 130852286480416) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 114908697059469) (lf 810727102260609040) (lf 1044917583901622294) (lf 114908697059469)) (node (lf 16308953267) (lf 864770298124697616) (lf 16308953267) (lf 16308953267)) (node (lf 15034097868) (lf 9371810776238875213870) (lf 15034097868) (lf 15034097868)) (node (lf 16443662517) (lf 140749837656120) (lf 16443662517) (lf 16443662517))) (node (node (lf 963870385950048390) (lf 1134996726765027356) (lf 140751447654432) (lf 963870385950048390)) (node (lf 106115288719541) (lf 98966515908636) (lf 106115288719541) (lf 106115288719541)) (node (lf 778315) (lf 1130512367248523272) (lf 778315) (lf 778315)) (node (lf 9445872513900345131228) (lf 1130537662861443182) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13221666949) (lf 3260711) (lf 1153051256106614792) (lf 13221666949)) (node (lf 8412526037914533249156) (lf 819754099167117364) (lf 8560181070686570725444) (lf 8412526037914533249156)) (node (lf 140750441922744) (lf 12080185396) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925315) (lf 936833944576983060) (lf 1925315) (lf 1925315))) (node (node (lf 80999653353768227677749252) (lf 3162467) (lf 6789077440436839301140) (lf 80999653353768227677749252)) (node (lf 3020251173) (lf 1144031966183538774) (lf 3020251173) (lf 3020251173)) (node (lf 100344827939107644646129676) (lf 7822284270745919422504) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389500973) (lf 1130512369127571492) (lf 8389500973) (lf 8389500973))) (node (node (lf 14161207443) (lf 756694357796782104) (lf 8560226081394077073430) (lf 14161207443)) (node (lf 134702591025301) (lf 92369177608216) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308438262509879364) (lf 9371900851529957670964) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13798700558169410289718) (lf 1107993270875504708) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 84122774184073) (lf 12214362166) (lf 8707610890496253411364) (lf 84122774184073)) (node (lf 106115288604825) (lf 8264898035527627112476) (lf 106115288604825) (lf 106115288604825)) (node (lf 9224371956932425629850) (lf 698139315498287116) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17249067261) (lf 7231790284410349322248) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 13355786375) (lf 3408193) (lf 7231862344203410636812) (lf 13355786375)) (node (lf 127005875298439) (lf 954863187500105782) (lf 8781713136357328388164) (lf 127005875298439)) (node (lf 97926681115943859833552900) (lf 116561118134336) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 882790749182656534) (lf 16443580645) (lf 16443580645))) (node (node (lf 918820095555379332) (lf 3309943) (lf 140747420729364) (lf 918820095555379332)) (node (lf 131403384971431) (lf 7084252365015470014480) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707800064226900869260) (lf 918833285130780716) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735147) (lf 1130504672680280102) (lf 8523735147) (lf 8523735147))) (node (node (lf 99516339626131) (lf 963859940656201752) (lf 1107975676205760544) (lf 99516339626131)) (node (lf 30239992635415) (lf 7084306412609045069848) (lf 30239992635415) (lf 30239992635415)) (node (lf 47834326425623) (lf 9371900858127027437632) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577896681) (lf 1044949473161969744) (lf 16577896681) (lf 16577896681))) (node (node (lf 1286173) (lf 15033983072) (lf 8560226089090658467876) (lf 1286173)) (node (lf 1564843) (lf 7896071240443822080028) (lf 1564843) (lf 1564843)) (node (lf 14832804045) (lf 1130531059214909452) (lf 14832804045) (lf 14832804045)) (node (lf 3285391) (lf 828737101985218568) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204359) (lf 3260685) (lf 7231952413996934955016) (lf 1204359)) (node (lf 53330676293661) (lf 98966985670700) (lf 8560181054193896308774) (lf 53330676293661)) (node (lf 8389107741) (lf 116559507521576) (lf 8389107741) (lf 8389107741)) (node (lf 12986944728738600452128) (lf 882790748645785614) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 92918464454791) (lf 3539277) (lf 882783596853854222) (lf 92918464454791)) (node (lf 57728185999397) (lf 116561319460936) (lf 9003056057440805912656) (lf 57728185999397)) (node (lf 57729259987013) (lf 139654889193596) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 101165472088096) (lf 16577798375) (lf 16577798375))) (node (node (lf 2214731791) (lf 734170311808974864) (lf 1153030366190682132) (lf 2214731791)) (node (lf 4362444817) (lf 783705503087034384) (lf 4362444817) (lf 4362444817)) (node (lf 5436416017) (lf 1135019264605519916) (lf 5436416017) (lf 5436416017)) (node (lf 16443662547) (lf 891813891691561016) (lf 16443662547) (lf 16443662547))) (node (node (lf 10256777044238889312262) (lf 864776894858919964) (lf 1107993268392067104) (lf 10256777044238889312262)) (node (lf 35737953558569) (lf 7822284261949826400280) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101255833) (lf 698140414741495816) (lf 15101255833) (lf 15101255833)) (node (lf 1024123) (lf 140754334580840) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4630618117) (lf 3178785) (lf 8707800026287440527368) (lf 4630618117)) (node (lf 88253503491431971867082756) (lf 138549404860460) (lf 8560181064089500958776) (lf 88253503491431971867082756)) (node (lf 12819292335) (lf 98967723868206) (lf 12819292335) (lf 12819292335)) (node (lf 942147) (lf 85222083526676) (lf 942147) (lf 942147))) (node (node (lf 11476770955) (lf 3440987) (lf 8707745986390446866446) (lf 11476770955)) (node (lf 828755251310133384) (lf 1144026468625399884) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13758980235) (lf 6715425583125804515368) (lf 13758980235) (lf 13758980235)) (node (lf 1925227) (lf 135250333057056) (lf 1925227) (lf 1925227))) (node (node (lf 936828446616682632) (lf 79169669586960) (lf 7305649325995941199894) (lf 936828446616682632)) (node (lf 33538930286613) (lf 918813493921644560) (lf 33538930286613) (lf 33538930286613)) (node (lf 5839167571) (lf 9371909855430677545006) (lf 5839167571) (lf 5839167571)) (node (lf 16980549845) (lf 891820486613844036) (lf 16980549845) (lf 16980549845))) (node (node (lf 31337759301653) (lf 11275624488) (lf 1071986461069115424) (lf 31337759301653)) (node (lf 106115288719529) (lf 112160655638556) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810635) (lf 1130531058946473992) (lf 1810635) (lf 1810635)) (node (lf 9335178535360133824700) (lf 140754334629998) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1543577607) (lf 3391797) (lf 7231790286609372577804) (lf 1543577607)) (node (lf 88858040197222780681601030) (lf 918833285130903604) (lf 9076689904751377694788) (lf 88858040197222780681601030)) (node (lf 581699) (lf 138550545711156) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 1062934734143586324) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 86321394720907) (lf 3178857) (lf 8707538824106122330132) (lf 86321394720907)) (node (lf 7315234853) (lf 83572547584016) (lf 7315234853) (lf 7315234853)) (node (lf 114912724082829) (lf 963862685005971496) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127590605) (lf 1130517866685792292) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 29138736029715) (lf 878300893584719896) (lf 9076861016248450646038) (lf 29138736029715)) (node (lf 9002857885867424759972) (lf 100065759117336) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726246480931749908) (lf 7822284278442500816950) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114783975) (lf 936857584546742342) (lf 17114783975) (lf 17114783975))) (node (node (lf 10268893321) (lf 13087801408) (lf 7674674287159932289060) (lf 10268893321)) (node (lf 516157) (lf 918820090991181852) (lf 516157) (lf 516157)) (node (lf 8389402717) (lf 85221546655756) (lf 8389402717) (lf 8389402717)) (node (lf 17249067201) (lf 8707529810309797806088) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 11208417415) (lf 3178821) (lf 8707691942095406694412) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 918839882200670272) (lf 8560226107782356140102) (lf 8486322024707295297670)) (node (lf 1026932878448541828) (lf 139650862661696) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906676933) (lf 936833944711200790) (lf 15906676933) (lf 15906676933))) (node (node (lf 96216999387275) (lf 3219847) (lf 8560027921910960783380) (lf 96216999387275)) (node (lf 1071952929991475342) (lf 9664036880) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7449747527) (lf 1135006070465789996) (lf 7449747527) (lf 7449747527)) (node (lf 139654017663206) (lf 1130512369261789222) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 117108525703317) (lf 1134996726496591896) (lf 936839987327189024) (lf 117108525703317)) (node (lf 135802102669491) (lf 810731499300421656) (lf 135802102669491) (lf 135802102669491)) (node (lf 12618104422856248672326) (lf 9298113888429124780108) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2105591) (lf 1071971070926241872) (lf 2105591) (lf 2105591))) (node (node (lf 33537050976269) (lf 17046683715) (lf 9076734923155465437220) (lf 33537050976269)) (node (lf 1466523) (lf 918820090991411228) (lf 1466523) (lf 1466523)) (node (lf 14832738461) (lf 1130537656284774412) (lf 14832738461) (lf 14832738461)) (node (lf 3449251) (lf 1044909887320227848) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335435) (lf 3277077) (lf 8707691939896383438856) (lf 1335435)) (node (lf 53330676293649) (lf 100060054863916) (lf 8707908129171172032550) (lf 53330676293649)) (node (lf 12685058205) (lf 139649252048936) (lf 12685058205) (lf 12685058205)) (node (lf 1585320401323032608) (lf 936833944174329870) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 92919001325701) (lf 3539279) (lf 1062927584633028622) (lf 92919001325701)) (node (lf 7046766601) (lf 138546787188803) (lf 9076861048134287851600) (lf 7046766601)) (node (lf 57729259986953) (lf 92363808931880) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 138001863180320) (lf 16040911047) (lf 16040911047))) (node (node (lf 1140957193) (lf 13087408144) (lf 8707908119275567382548) (lf 1140957193)) (node (lf 532521) (lf 79169669398544) (lf 532521) (lf 532521)) (node (lf 53331750395977) (lf 1135024762163740716) (lf 53331750395977) (lf 53331750395977)) (node (lf 9224480056519836713138) (lf 1044936279022436408) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782161559) (lf 107212853280796) (lf 1062958370958917664) (lf 118209782161559)) (node (lf 35737953542169) (lf 1008889885857742872) (lf 35737953542169) (lf 35737953542169)) (node (lf 1745049) (lf 1130493675550572552) (lf 1745049) (lf 1745049)) (node (lf 2056435) (lf 1130537662727225452) (lf 2056435) (lf 2056435)))) (node (node (node (lf 9463472261) (lf 3195173) (lf 1153035862943596552) (lf 9463472261)) (node (lf 88255274414894044026257412) (lf 810743601377476654) (lf 8707800052675719594040) (lf 88255274414894044026257412)) (node (lf 4362575905) (lf 112161863598126) (lf 4362575905) (lf 4362575905)) (node (lf 1990885) (lf 747682760227078164) (lf 1990885) (lf 1990885))) (node (node (lf 7453250302387237781643) (lf 3318163) (lf 8707800029585975410702) (lf 7453250302387237781643)) (node (lf 1044936279962468488) (lf 1008922871206674499) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535388872717) (lf 8264952085320225423400) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 17181925408) (lf 15906726059) (lf 15906726059))) (node (node (lf 114358941221000) (lf 1008913528579162128) (lf 7674728322658879438870) (lf 114358941221000)) (node (lf 64324987297813) (lf 702645107706527768) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309182611) (lf 7527136372163099492404) (lf 16309182611) (lf 16309182611)) (node (lf 139104664461493) (lf 1044942876092203076) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 18143619751945) (lf 1335340) (lf 1108016358136594464) (lf 18143619751945)) (node (lf 12416639145) (lf 138548935098396) (lf 12416639145) (lf 12416639145)) (node (lf 1827019) (lf 1130534357481406472) (lf 1827019) (lf 1827019)) (node (lf 14093884496544365527102) (lf 140754334695542) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2617368583) (lf 3211577) (lf 891789696731185164) (lf 2617368583)) (node (lf 100617059377319) (lf 963869287243235380) (lf 8781587035567761784900) (lf 100617059377319)) (node (lf 1630403) (lf 112162400469046) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 140747891441684) (lf 7047258181) (lf 7047258181))) (node (node (lf 112709673787525) (lf 3342697) (lf 882786895388737556) (lf 112709673787525)) (node (lf 3154468903) (lf 6641512492847125954576) (lf 3154468903) (lf 3154468903)) (node (lf 130306155323589) (lf 810743593928343596) (lf 130306155323589) (lf 130306155323589)) (node (lf 138554371817676) (lf 1071946881670430756) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 29139004497941) (lf 89620398800920) (lf 828752495148040224) (lf 29139004497941)) (node (lf 9002857885867424645268) (lf 116558433779736) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14832803989) (lf 7822338321638029361206) (lf 14832803989) (lf 14832803989)) (node (lf 16577781943) (lf 1062958374113345606) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416393365) (lf 13691805772) (lf 7674728330355460833316) (lf 12416393365)) (node (lf 1007679) (lf 6715398554930970476572) (lf 1007679) (lf 1007679)) (node (lf 6241820701) (lf 828747552983023628) (lf 6241820701) (lf 6241820701)) (node (lf 141304224555201) (lf 6789077433839769534472) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1122313) (lf 3293509) (lf 8707800028486463782924) (lf 1122313)) (node (lf 22542605918217) (lf 954870336271843392) (lf 9076734941847163109446) (lf 22542605918217)) (node (lf 5839069255) (lf 116561923440716) (lf 5839069255) (lf 5839069255)) (node (lf 15369543845) (lf 1062934734277804054) (lf 15369543845) (lf 15369543845))) (node (node (lf 783705509597364358) (lf 3441021) (lf 7231952420594004721684) (lf 783705509597364358)) (node (lf 3154485289) (lf 105562780467216) (lf 3154485289) (lf 3154485289)) (node (lf 6375923727) (lf 1008906378532012076) (lf 6375923727) (lf 6375923727)) (node (lf 139654017630382) (lf 1130531060959739942) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 117110136348821) (lf 10469531676) (lf 140748628738080) (lf 117110136348821)) (node (lf 105015642742935) (lf 1008889885857513496) (lf 105015642742935) (lf 105015642742935)) (node (lf 16577650899) (lf 85221547401228) (lf 16577650899) (lf 16577650899)) (node (lf 17248985321) (lf 1107999867945271376) (lf 17248985321) (lf 17248985321))) (node (node (lf 85837127663781805736280076) (lf 783718705078321192) (lf 1153049058962374692) (lf 85837127663781805736280076)) (node (lf 2056347) (lf 9298077833243826683932) (lf 2056347) (lf 2056347)) (node (lf 794719) (lf 140754333827084) (lf 794719) (lf 794719)) (node (lf 3178761) (lf 140746615422984) (lf 3178761) (lf 3178761)))))))
set_option maxRecDepth 524288 in
private def p36601 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x158c0c15403917e2142a00d3fd23ad4ffe2df84ea8b0b196c35745818b0a16042e753fd8f1e47e29fdc2e504b14dee22f937aa7f301ec98d47158e2a19ec32b53f7837645929fac67b0ac24df2439c45d10e54fce1b993dc8d1f1a3c2ba8488a7e34f1c02d88dd27df023c9f6c8bf100d4fae0eb93e980d602a21c5c6a300de12421c4c38907da0e2a9f3c03f025a4eda9b1c22526c54f7611393dca7cb089c171825901ea2134476881ca7c7003c00581a4a7c3002c0d353df844e0a2412c9395011d4f76344806304b54f6e22f848aa7b3089c0a181b706d2096c0ca884f1047238441153d7856a02aa9eac075091d0d7e3ac875b03510d6e1af83e506b54bf603d92fca7a7161c24541ad8b7216d421c87c8835306b400b81a8a67f1d6c99f53d1a38a45c419f90eea79f3f247fd833f1fd94f36115804904914f2e1d08393073a2e3a371c14703011b7e371863d0dbd4f26102814725894f1e34386ae86f319fc128437786f20ddc20053c5886e0e0a9e1c147034d1be631d863d0df14f063ce8102a5d319dc974423b844a00d416d823aa77f051c0c353bd82fe0d629ddc0b501f54ede05a80e882e305c49db4277845a1a9413b53b987a202b25a5cb4b277121a6489885b87c221d4434437586ea2434479885aa7732d8c1068bbca76f17cc95a53b5a76a4edc10f8b58a76f2d8c9dac21b043231ca104c1e904114ece1e88446a7634ec410c821316754ec65ac820d17651ed65a587b481cf07b40f480e6a75f02d407e47c38f861bda9d6c3c3079e06029d5c36b04b54ea62198446a74f0b7437d53a58032195a9d1c45700ce1222474c8e111d14e8619384009f8b04647e2539f83ae4d529cec04f03054e6e11686a10cad4e6611381b906e602249cbc25b272b1bf43ff5393829e16042a0539185521a840368272a71f02a4055806902754e36046883f907e4e2e47b8800a7131bf446b5387910623d43ff5385894e126c6d753839e560ce472e53818a9e4dfe47f88a591e622929bec45d26f7011423c48fb8cae1e7c38d85ce8feb23ec3fa88c30c311e962eb87a4a6f31154235537791ea220a8aed15d22f209ec8b3515d85260a1c8ae53758b761734276537386d6330a9b8c2250475433e0df81b9038a433a9b7c2f30df51e963cb87a4a6db098437d536b9d52394c0df81b31b6a01ac73d4e339c66365c0d98d929c6706fc0dc8e32a6cb1e7c9b2536988aa197c250846aa6cf205442053658e2e173a9b1c3390cc200e411e50618752217642488f510b9414e8298125021a426a829d053023641829b0c7410f654d7e0a3818281df12bc2ea84c881d703ac00680eea6bb1e7430687690f914d5e20a86d30f5116a646488cb10e1134630593568997132c2d484d0a6b7174c30a53598f3617c439b87b6a6af1e743ec84350f952d2e10d821516751ed63da8b4b04262e6a3dac20d04322fc2228c5f50f69062e3cd87b30f6a1c5433a8656830b0614007818a889f08ac021867d069a0abc12740ad88a20f8c22740ab815a002c055535580d602aa9a9c04f08e91fae00487eb0fd14d4636084b8892701e4249534f8f3a1d443e485bd0e3d4d3630d87bf2697241c4604829918a163647988288927117c2c686a309254d2621d87cca68f19c423953458ce60a9c35a5343845a0dec1558274a683198411d484788be211a99fc4390f8d1fbe2c384908fcf217443087e70fde23ac46d874f0c5e1aba99ec32707094cee0278186a6734ca442f533791ea235a99ac14703551f363ce87cca6672384430532588be4c92998c45d04560144013532da65a1aba997ce2b1c52173a996d32911b14cae33f805108ed21fe45f887ea65323dc41f532787222daa992c58909194c8e34c931e908f162424847f38fe6211a05fc1ed017d4c8622f848ca63f117c247531d8d4e0bd298dc45f262d4b0600e81ae913b4b0444e53198d761bda98bc6a7091d4c561168276a627051c0d248999132242446042078be6081a988c45f09254c3e97b861aa5eb07a497a530d845a1a9c13b530b88361132984c87b102b23b440a5307883a1132979c1e925e54c16484889890fb05a443e881f91c2207a981c5e909d94c063cd87b4a5ff23dc43c52fd8d4e09d297dc8c11153242445452f9905a230a3fcc7f911394bde95f88c29163232c45847f78fee22b2975c1e925d54bd62fb92f388360822978c87f117e2112975c5f925d51f1e3ce87c6a5df21e447b88d8a5db07b407e52eb88460822974c6bb0db54b9e42c88f311fd4b96323864d0ded4b8e31d863d0ded4b863fd8902a597104c96552df920e23e296ec7990c0e1ba43dd52db878a4aea96cc38d07ea0bf296bc22f0462100296ac4b70b9d4b0e3cb92c2a5a701c407e486f90de20b647e882c90af23f442b52d188c2118c2e752cf8a6e154a966c5370af54b2e2f286cf0f514b260f385e503f94b1e20f817525694b161048205083e061a961c5e50f4d21ce33d84788dff20f437ec8f51091040e37e86450dfd0406080801502051ff63fe8872919f1f9c4678638a583238c48752bf91fa23ea483c909120d4af61f2838487870f0c95dc419088d20ce483890910d91fee3fd8832a573146495bc5ff0c35081e0f48177040d4ad60f48206a567079c2ec8409042e07f230fc4b509d5187630f85a50c394ac636283fb0b9d) (ReplayFast.packedGroup 6 0x18049a6415da3ae43d48f791e50d0e122c0ae849723be4fd48fa836503ae44e40a1836723f111ae14593dc86cf1c4c1b68575032a1d3ca14882686cb43d48eb848b23de479424b91df27ea47d419e835b0d560d948e5828b05722daa1b2d1f9091647bc8f2849723be011403680a904f2475c9fa91f50cba1c4c8b28441075a217c47b870d11ce47c439486770a864df219bc03b08ae236446b88f711ea21e4441846b08da12242a585470c0612bc2d988ad0af508a69c486ae82bb43d42458ccb2272075c5c591df23ae47940ae8228858f003407f4229a3ae47bc14e8b7082bb00ec8f7865f0d0e115c76a8ed104f240148fb86af11b2235c46d88f711ea238446888790fd2220c430846b08da12242ed84af0a8e15c42d988bb1196219ca0783ab075a0d941b38747066e05741f0822900120b1c31c500584f2517a5c5c48b27ea2e2a665d1d721ea47942459005239601b49dd8ccaa00b47bc14590049997475c8f7829d22ca1104a468ccb23ed5236343836d0aea1f9c1d54ccba3de475c14e91650882332ca45c77701594eee9dd8b5aa00b47bca1a93dd200a47daa2fc03b23de197c34384570d5e236447b887908da153480253bb8916459405091d723de1aac15c8441165e4eec8b290ab022e2c029ddc48b01424eec17891f30e1247ba597d16521ea3b4c83981f102462cba1bec22d06f94f4e35193d2a87f230c451c8fd114550be0a585cea81b15349fdc45508d94e66113825aa62f089c344943ea5fb042404650058ee247d246fc22d25f9201ea4791f689174ff42454491844e4fea245c8df08be523480291ef053e475c24585870b1216648fb9139037a0db45b6931728a9122e8eb9005281a237c802848b21ea4e6422f880700f212429ccd48b23dd201e01691d708be47bc14f913900ae201c25291df285e5242403c45f23de0a7c0478807117e2144384949523e61a7c248448b91be523480291ef053e4e6424551f9a3ee1ddc8fc448b88be47bc5b884a523be158c02784790c76122a9ccc8df08be523480291ef053e167c0e9913922ca015c093939928be00a4018807523be124431d8478a733117c8f7829f024e022440388bf10a2525424886830d461a9c8fb9399239552568f7807b00ea472ca1290aaa9231244a45c69f28631c248f9542fa3de01ec33d91cb27ba47d2456c8ad11e622da97ec37b25f95096344940a91bf40148f7829f23ca127c02d88df0f1247d4a4988dd117e201ca12805b08ae1df48fb91ef093e0a7c3c491f52926235c47a88830d1e44e434384890ad6237445f8807292221240a3942f2862477c0278187076a522c0d591cb00e2502c85548dfa00a475ca0688dea85f016c8f7849f053e158ca1791df28624f1aa33c11f0119237e802948d23ca475ca33913911be47bc24f829f16e1521e2a888a311fa2c4e461861491bf47bc80291e5093e1a1ca46829f036252440e9880921ea4594435802d024e237c9f88b130b0a196432f813f23e2139c8ef546780b647bc24f8457053e06f4a43868f23ee1dc48fa865d278e237445f880728cd524e32e93c686fb1a941be548f8d4a523aa48c1b123de127c14f9466a91f47bc386870923e247e48f987c38d761f0aa46d1ef0d564ff4160548ba3de1a1414f8457093e016c244868f0ad644e403b81ab028e509687a802d284a023aa18c03123de0a7c46e88bf100e50c40465489a5de4f1a98bc07b262d521e8f7849f053e220c47a87ff28cd521633886b4a8e3076ca385483a72a0222a1dc079287515762ae85cea75f01d49d753d980c64f6242ec85d0755123e34c845f00de123aa40c45f00f6123aa3fc6950d6951f622083aaa8f70114338937d0b3e02a2a3cc6670a9a1ca2a3bc28906d641849d5481b91ea206aa3ac01d020951ce0ee9471808202a2a37c671282d50ce0339432a8db182c315546b800e064aa0bc563282d51a6a17937d23bd502e11382852815519ea188090a8cb19b40495463a85e504aa30c64d0df5517e09e8af4a8bb153465e545b86d25052a2cc1dd00820292a2bc22d25f951563b08388a8a7073c0544b8ba1ea475c8fa835b067a2e2a40ec8ed103a03d2a28c45d08f1513e87a944d83824592a19d41527560d84a1991f6a89717cc10254498c7a1bea597caf1165e106c1015447a3ae45942208b95088e0f0c20d8b450dc607c487a544599865104665544387ce0bcaa20c43107060f94223482191ea2082a1fc36904b5139e22e804b09cd50be2b18565285e477a9d5c227275550f60a18194a8771a6442354398c92192c013543785ba03faa1ac45706e61a3ca0a9403a806221a273c4e908ed136627384d90b9d50ce2c581aa8fdf117c34b87eea863049c8b2542f8cce47d2a16c6bb0dee50ae3a88656a85321ac4785427845a09d2a12c1bf22c9508e113805927571a449d540938d761b72048c0910002024a1bec37d04e9508622a803108d9507e35d86fa83a3074499a541d84be1beaa0dd40f0755505e22e9416a8330b2c200538ba71621e2a08c2270d220dcc12d51efa82247baa0bc04f08f15056113869304b54d0e34d9342a827150c2b1846d23bd50463c591f8a81f11048b25397844e06f41b49397012150360e29164a8170b8c12c540985ba0412a03c8dd0d5d4f761b4833d20c24f7233dc00b003619ec2b08478a80b)) (q (ReplayFast.packedGroup 6 0x24262ec861891fb017c9f248f780b24f7a47ac49f27e123ce144939691db07a49e448e383d24b12470c05928ed23563d092b084eb117413a48d380aa5092465c05928151c5622e87149193019ca1a468f88ae1a3a45fc06728b522f6112934091771e5c9ab48b98f364d82077c50d01dd07f60f381fc8f571e5c3d54239844a08e211fc225047d08de1128236847b089411e41ff83ce07fa100c1e7040107ee0f381fa88d31154234446f88aa11ba12ec22704b9095e11382568913115c2444259844e09623e0c7990f811ef63cc87bc8f771e643dd48758f2e4b2a3d3c7970f4d1ea63cb87a88f7f1e643df40b390ea02ca41ac8751069219646588649017232c405489591962322435c8cb1129202643588088fe322fc3f84887917e221a412c8bf1049206645f88188fdb238c3f6489391c6224a445c8e311152166479885890c723f4431480d91fa2032447c8fd111d219e48488669077238441d483991da20e2409c8f710251f9647a87e48c73235431c48b791a618e22d9c8bd0b6522d645b85b2916722e42d94867916616ca432c8bb0b65218e45a85b287c3219c1f0480f90ca0f82406c86307c102ce40780b29017203405947ed901602ca004c7ed00111f963f280088fe31fc40044ccb83d2512a5e4c69f27b52e2e0f093d696e3019ca0a4b4588be4f521bcc22b06f12cbe11693908477199411d48eb88c64e4a468c46126a111463cd845091070a5c9b1487988ba4d4a430c0792649217e22e9346908f01e442348278d364d120a8c1eb02a11c7e3cf871e859b08bc16647c58f3a1f123e4c79d0f911f2e3ce87ca84e708b41394271845a09c225cc4610971080e0f48202840b07a4102420b83d2082a128c22b04a1093e115824e849708ac125424d8456093223ac45d08e911ee22e847a8d8b1e8436247b38f361eca3d8c79b0f611ebe3cd87ae866308c4198454188c61502124c22b04911ede3cd87b68fcf105c961447788ba11da239c45d08e51d3e03b9342891710e49ae438180f64c321bfc45d265509d6270847680070fd41f783848003209c8f280030916220c03391cb23de000414e91d706f601ac13c822d04ea1a84a1840018002234441391e500060184855848b110601ac76991ef26aa02a409680450082459483991df21ea07c424b8bc916e2512c1018cd5083e058c65d436584be0402000c48b104e4794001806723960aa446880612156220c035885f013a04b41b28001262641cc8b2848b104e4794001806723960aa48eb88d111063b4c87a81c103e2511c5a283e304050006245882723ca000c03391cb0552217c04e836523ae01848559165088204b483980010ad6220c46891ef0d0e01ac7698ed706c20e041bf81a104be47dca2381050fce070405d83a721ea1604199855f030d0d9641391e50006122c8b288d100ce472c116888300d647bc24b91df06ca11742b1847526fa19dc3a7485f8916209c8f2800300ce472c15491d711a2220c03591ef014a0114020803f23be125c8b28441165d000646888830352209c8f2800300c242ac24588eb025a41cc04e806723960aa48eb888311a24594220800108ae47bc1b0837f10be332ca2393c70382236446d90f511ee23840a3887910c2504c5c54ccb904e4794241800291d7209c8f2800300ce472c245888311a20184855806b014a003400780ff04be06aa1b2d0f511a2209c8eb81c106c9234624581d7110522b603593c284b71a24113822904b5220e456848b110601b489c806526364792456c48b110601b498d8002910744e444191ca8a9716cc1f0854b1175220e0318003104f122c8f787090dde47ca246c45f0ad61232403c11715e91d1e00e80e48ddf01bc2b8c69f263d139e037931a8717117c2c3838a88f31a1c4139337278d057633b84e680074ff40ae91e523de475c001849723be513c245804508ba475c0d8856308f211d43218677100e332a001c00323ae05748f28747289d000e0ae81b123de479424591cb045a01b4001849723be011405482a923ae513c24581b1008a029422e856308f211d433b874f1995152e46588668007472c45693fd23ae43d42b8848b00da05740d891ef23ca1a1c22b829d278e235c47a8883091215ac001854b23ed000e8f791e50d0e115c2b8829d278e235c47a8883091215ac46d88e110c223ac46c88f710f223440ae81b10d1e44e4245806d028e06ac1b091ef053a15c4020916508820e9c19981870aca518c8fa80030e2618e43a686b70dde1ee48f98ed18d421bda2a5c54b19974fdc89c454b828e152a5c5c3a711cf0ccc0c348ada7fa0574a2691d690bf122c8f7865d0cbe47d49fa91de90a721ac429484985164c5a413c22708ae2124441825b09120d843f4c56b0355152e1c081aa82bb05748f291ef0a96125c8ef856309164df433b87e8900f0104035874f01491fa68f8870d23dd1d3e0a3935f004e03842fb84b709e1152e2a591cb28021d1e2b8848b03ba47bc343828b0d5e235c47a8849262e44e403581472865152e9fe91d70a9644e42b891ef0d0e115c14e86af11ae23d4441868f100d152e245806d0ae247bc343829d0a961aba2b8c48b23de196432f94688a9747bc14e814709160774343845711ae236c47a88e111062184244856b03560d84a0d4547808a4faa0aed3fd02b911b6306934886cf) (q (ReplayFast.packedGroup 6 0x455c958825903ae01ac23c90c705ba51d219bc3ad244a019c34482831f423e9432f8497278e096c1b49157066e075c0358479028e44821d6d38925460a7446d8fa11f4a4fc41529205044a19841d6833b06724ab489093f5008207742b29271030e00f40a0814722ae139c22a8687092e01949e388d911ae4bfc3f5937726f24fec25884890bb614dc30185530b03229445a43ada7124a8c9f882a5240a198403683ad0b0244821d6d3f1054a48149c492a3053a3e9c46d806d1106210c99983ad014a4f7c9028133211246ec16a81c116ed4fc69c492a3053a236c03694732242506c65d8fa727e202a431d86a70b3e4df4946849724e1506e19e8339255a481402194158cfa093a9f8c06d284e09cc21b938925460a7446d838f1f4e4fac1c391bb07ca11042238cb89f4f011402192711f4e481246dd41b11b61e1495148dba8364fd4938833300da0e3c14e865f1f4e481402182a5282a4a3424b93c711b64ccc05483ad83624fc41d64fa78cbe01b441d8fa6a8370ccc036838f255a506c902835b0cd216062c08fa7a6364a322c0c06d240a0a3ca3982ad254651640ee80411f4e3e8c41d92710ac611d4a12849b253e04cc29684d309ba42248dd85a30b020b548ab81bb16a150969e388d9265208f401a9369211120ee01e8497107608f2a0dd2ad066601b41c78043054a4e4c951829d0cba50549468687015206c42cf91bb08820eb499988db0d5e125c938867f26f95056152804300da1a9ca2b93eb04e6504e1938437070d503e31d931e8337066c0a85369825a04cc9b490c6a7270acc02193dc90774ca446c93c6902f13ec9c94631815e0b5401a805d044a050c0f880cf1022205c40c881b0fca20ec42280f50c6208841839370a817017440d882128d603d2440c50924e2422427782d5097e2df23f9c8810fe608f2a01c29304f60a3c95192250e9e491aa00c33911064ce41d644e789ce4a329fec4e1253d4fde3849392a7e311048dd53e58cd64dc497893faa7bf1c4494f53dd8ce609329ebc67f049d4f5640a8008a79319fc12653bb80860922996c8830cc24cb29cbc36903254e4e2b892a8a7234a8c9c4c78b255d4da627c929ea6c713e4946481f903e210a9b0c045014d4d761c7838906d2331a9abc17526ab107c2fb92b491cf00f49fd823d0a86239a27ac689051a0962277c4ef0b6e13d29a6c69300ce4cee37e943704b14cae17893178d424c52984c2f12009157e46c92ff0a224da22aec55f0ab9064e0a181b703251afe3968656816f1afc05b51f58c32218c46151d5828e4cea8b2c2cb0cad42b60ee90ac816f02dc1665137850622fa879c695283d198e33180af006e0b64069930926f142ce2fb9342a15b150c0c150a7887210022a5c1f303ea152a852c5eb0f5d424e33b86d8a0e320b4959484980c621226b0c65f0d5d2e7e2f484ea9723235c9e34b5b8d761c520eac001173e2d6c03681d517220ab48b241d596b601b45cf81d5055a2e4605580a9007e04ea0eacb5b00da3b4c5cf800103aa02a40148045007e010427c80ab020e479c8ee9071172a12fc057887b102a4c5c06841d5800207545cf8d6116b62e440368ed3055242b49a64ed58cba1aba5cac03723e92e460368ed326552d6e6b08b9f03aa3b545ad8b910f2243ca5c8c2b5214a424c8538369212a06ec2208b9128822e52856c4f9000142a633393fa96b73b5496c8d61173e075400084f9226e458c5ad81bb0f22475276acd611daa4294856828718263b5485282b903aa358498690b321514d4e0c78488a167424c856828711921df485953518ac6514276ad30d1da94d368ea916303762d6a9a3c2e304b14d161f1838ca3d701143388476a16316fc315509186da2d5a5cfc0011ac207740f08b9f2122429c38890ad0f0a0d6c9a290b0a1e742548538441212642941b4828328892e7e0f081dd261a35840008b9f09f243cc8ea878506b647ac9a2c33d189d2e7e0f0800109f22e7a9a1c41b25692e7e8b18119160202845cf8c129dab000427c8ed500014d063c580aca0e741cc8ec828723914cde2fb8204a65713e489b53258b3e514298bd07122c607c48794873828600cc05787ea8acf159c439530d80de4c8296cc06f19a94b2e25b80bea58b3b3476785cea58710dc96c52bd897e4de28ebc66d0d69472e03581a683ab0754007806b03ae069a5cfd1d723a907560358001173e4c848e581d5056a4af20eac1d50151472e0359321239507560ea92bda14e13e48ea52b180be0b8c3448258a3fb1a7c98851f98e221c2c8fe51f7a8062dc28f9d2bd08912e7e0008b9f23e50cd61688335101947d625f9368a3e701ac990909509f2458a8f8c67708ed47be35987790f0a47b638f8656a3cb05043f54b9f973e4faa8efc6950d6a1f5497151cba39600028ebc29d23cd2e7e0358001173e0ab499091cb9daa13e48b2c71121592fe606b8026973f0e3c03580010572358487a80a117f22e7c9e191cb038211048b251cb89f242425cfc38f0f1602b427c8519173d2fe69908bf8a2cb35245ca4d618a2a00026a4c7e101592fe63c591ec973f168c5cf8d610382083c1cf909117f205fc6a451398bda107c10450f580d6075c05250af8bda0812855c4f909ee42ba839c29d05064732802c6a104e53b5e32f93c69dab1c448f34ed38d4e4c4266ac6992621) (ReplayFast.packedGroup 6 0xc4a5f808d0ffe1bf494f9225032e0d841c4939916e252f20cbd403248e205c114904d218e01540689271006252fc04687ff10421bf494f922522ae22fc1b488f3251a1a0c0cb9247253e48948ab8369045241340de8b56a80752ec923881704524134863805501a249c401894bf011a1ffc41086fd253e4894a019157117e0da4479928d0d06065e0d881970ad64f6aa5dd387028e205c114904d218e01540689271006252fc04687ff26ee4a7c91281a5035201e42b5928d0d261222a01c1d3270d236e1b48afc902f431c114904d11b64aa4114904d01a249c425292a30d2a126494693db0ad650ec8ab929f244a431c02a88170ffe20848dd81b9032e0da4a0153fd815e03d240bc0d124e208a48268499251a1294951943b22ae00c48638055102d03469c3929f244a08a482690c700aa013c06890890ace51bc2b192a32986481401794c52976023425393fd10f153163ff86fd11a5530e9c39351809e19fc9a84567a70e4a7c9128229209a09fc144828d240a491ca2d92a281a3530c9519387009e159c956865d253e48943448229209a0a348638109015e0154954856328a211d431d863d0cfe12ec90280d110964e9e9d3825881a308a4826802b10264ca4068944b047a07bc923833303be0612a30c64728c1530ea379386a983012412654bd8d124a34a1d92a2a72f1ffc4109396a84b0ce411b5387a24208a48269387248e070c94f9225051200b4863805502260b8ca5e808925461ffc37e934704ae1a4c1b4942525194e1e9c39120a97f52ec8635387a70e52f4951549f8cfe527aa5ed29f244a08a4826828d005a431c02a92a902264ac442893ed011202340da849f22ae4a3434f8846a97708a446d904ca9730a44334833f011220fc11e5391809a516a473c66b11cd4a7e94f93908e331c64198545f900a4ccca2f547da8fa491aa5bc67f00a20932a5ad2ff04524134015824b281b196433f867d281a49c2a59c07706f6509aa54d2a90d4208a4a54904ca903013433e8353049d4a7e95486a1253e5202a58c8ab0aed4abe0258474a53f52c49388229218e13e494f92af0c5214bc29a84e1026952c63438229209a127c14f90c7022601547d08fa50062197c04688010ffe13e427e84ff25fe4ddc94f9379091212eca4c80c1255e52be31481350a6552b633093f0a95710c496d54338452413424c94330d6952a624f9481a9024a32a53c031011d52962e7814b0a81528e24f93c6a5fb00ac02a92fc91bf0a8c46f54a18b123b4aa4fc05128a1205e40b8088a93b160c2be85ce82d305a411e52a9a7124a8c38492a8a80f4fb4a035435a86a4a7aa4dc22928524132a4cc65f28d1525e2b18878a92b19fca355491824e46eaa47c66b26f212ec9db548d8ce251aaa3bc04f0acd51ae0258274a8d34fec9bc85db0a6e518e26688931165517ea3e91ba8d1b19a49f844918d1a1242a2dc2b10ce60d2c127544f8d1a232aa25c33b289551363359378a89719a411e52bd8cd64af2362c4b50d89511e1938386a88b1a645a2481fa6720ea20b4c81f02d15106114904d286f07148dd4cc384a6491c8ab838906d2330aa1ac129237550ce3389270a86302349ca8258a6d34da49518229209a0a6ca015429837e46eaa12d43b22ad5036a0692aca83708a482681bd036a491c1a59120a807491c9c3c78d255d4da6114829f20994d8e353827291b704448dd48818452413440bc1b92375096e9c3808a845308a413c8881007e096c92381e1015201b4a0192248453220401f825b248e0784114928d00de0294099812d253e205c8634229910200fc12d924703c208a434386932546489415a83ad80da02a2114c88104b6491c11492a326d22e2a114c881007e236c00a8711253e04cc114849724e213840744229875a236c036922500d2431c11492b091b7220401f825b248e07849b480a49103220413c825b248e0aa491288db22ae018c15a92a30d120abc9029089006a0b5445e883d0dfa4d1c863806904b20b740f08711253e04c416380a49103422412d924703c2220494f80ab020e04c486380af26c601bc036928d244a1a4c47e9403850e4e3e3c892a2a6c7220494f825b248e078405591bb0262431c08388db22ae4224a3880a92242010c0d9863124092206284825b248e07844408045271d2206844812511b6455c9388455006e12fc44090c7015e0174a01806f26c5500e46d91572112096c92381e128e202a489080430286481411282d50fca2044069488184b6491c0f088db22ae01a4a3880a92376448402181b31102481246dd08911b6151c938803700d6096c92381e128e202ac9f59121020e010c902940305aa19ac9f88841102a506c94f8131218e46ec05781f1019d506e28484bf09de328246dc25b248e09e415782b50552481495192250cc21a249f8883d0dfa4ac486393df0262236c430928ca7ef01a409680b526994fc601a82d526e1096e12d9390a6771e149564fa780760ce411e48db80ce01ac0eb80a5001a00a4021803f240a422416a9371267620f2273c06306d24e6212dc25b251a01bc9fb44b18b124c321d6c65f0cba49c49fa92ac84b70eb4912825b09364a7c25892af0c5214d2258c6890506041c0988133218e422419bc0af11f9096e19b927127ea4ab432e83ad244a019c34482830d5e096c46b83690dfa)))) (q (q (ReplayFast.packedGroup 6 0x1bc637887bea55b057c0fe4345a5ce0d12954d3e327d54a363f0928ca54705fc95a528d878e02b2938c7390f65491e452854e8997033426552258e6e1eca434c8690f814816219844ca37717b49a151578e921ef2265c467224220c42655121881a176c066820182ce0802844c3cf015941363f093b89f4b4b8ca3f4831912620c27d0c043015122c645889109ac321ac481489f8cfa092a440c4b90b9d20e602791f0903f10c41d792ba902f0eec056480f809a0922405c25f05e5200e339824a8fdb17b497946138bda08222a5c07926410ee621883b9089512ce33593f0887f073c9e143e1808609321d2c28f27e10dc6a25833b103d0d9602a811301110b4e0e18fa7107e0242167c22508ae20043ff93290dfa4ddc9b88b7109120b4c167837106de064440787eb09661fb2059d389016508a6349825881a34fc408f938c8167205c9b480d1255208a482692a321124814059805700b2016c8ab9225251a237c17894a90702491c1b092c106ca041ca2f8090816702cc440928c858b052419840b3a54608a48268687093e02cc0148031005a49c489083a525461a1c114904d093e02cc014803124e200b489083e109124224902936911ae237437e93ed26120b121f0c229209a4a8c24f8687110e23741d2d089240a19fc95193691daa4e1c95642c59ac250d404840b384524134951849f0d0e4224902881726d20344954933b0ffe4fb437e937711ba122498483a5031a02cc27a922505e20a8c76a92ad0cfa2d4c9ef81e2844301cc99540b3a1124814114904d2546127c99d87ff26ee1a1c37e848926122014999881726d2034495491bb01664894039932b05460d84a3e40b3a5461a1c114904d093e4cec3ff937709120e942b786fd2612180c401883908ae4da406880f125521b947d08fa5044e2dc4215836f03221f9425982c5024e02cc2a58220816712cc059880b113e16cc1f085050c2610fc11143a581a24a8c3438229209a127c99d87ff26ee12242b5915726d21bf41d2922516e20d8427a82dd00e251d40d7422184524134093830f04410e96068807121124814114904d2546127c99d87ff0dfa1a1c9bb848926124fb446e88052666205c954932b05e20a8c9239089240a4da4114904d2546127c3438ed5255a19f41b080d100e246ec22083a5066604140068250a80719f49efc04d270f0d4c12853098ad642249028817045241349ef940322ae4e1c1519308a70f08a440b9369244a0afc5b8836103a24e1aa01c81726d208a482681bd031e491c5b882a324494f7e9b480d100e601c49129157031e2dc299dd36904524134a48808ca113205c06882290466422403982baa11308a482692a311024a3424f805b26d24cec844938f805e047c9c694aca67708a411992a3102e034495480b505760bc407f812f27bd4c961788104a583034403a92a90d3e4c44114904d037a16248ab529f823e0242440c0d1162a4aa240bd2a901a22c5494f8229209a205c902802f26d24b0441e937106362202960c881020e4a3495480d10ace48943498229209a01649b492c091034a3494f92a901a2159c9128693110208a48268817240a00bc02c9369011a20043ff93290dfa4dc41828258a5831bf412c82dd02014a7e40b92050cc24a8c334933a9987182c3e4488181a24aa4114904d162a4a3424f888125452c5603a857091034aa434a9432902f4aa4114904d102e22042b8928d093e4a8c34a86730d69220640b92a9110215c494648f7827e2c52440c8f711024e3a47bc229209a4a7c890802d255203442b392250d26205c92381c311ee0b74a3a92a901a2159c91286930452413402c929f224200b49b492470386023c3ff9377091215ac37e8b7106c2200497f8cc311024a8c40b81ab258249c4854933aa58319cc0289324a1531534854529f91024a8c9548817045241340688567244a01649b4804d28b6491c6618147253e1ffca209403011d4a7e0a392a901a2159c91286930452413402c93690dfa4ddc5b8848906c215ac0d74881845241349b4888125825034890804d29020d2c956824f0cba4a7aa06d2c111024aa40688567244a08a4826805926d200b40478801281a0d34956865d11e95036114904d005a4bfca06824f009252d484452c191024aa40688567244a1a4c40b8229209a01649b492471986506c890802d011e23dc3ff82dd0dfa4ddc5b8848906c215ac960810501a1506e40b936901a208a48269481028e4ab432e88f5280700c40159271211202d49984881845241344409309a86e491a440c229209a22041a59429224122060d8888122ae4c249c3d49b22414c2640b8229209a4aa40688567244a01649b4804d028e093c32c8478a53f19fc93890c7806223d240bc229209a034403a928d102e4a8c24f93691825418697f8059044e00c432f87eb27f64de425985db0a0a22ce3fc88b29ac34da4114904d27da023c018802b24e252548444cc3a55203442b3922526d2330a40bd2a901a2159c9128075251a01c48ab800b26d219cc127833328361e4492388bf06d241822b3c07326110346114904d253e48949c380d104fe159c0269204832f1a2435740d1902e08a482690c700aa03449388031297e02349f688dd2806065c6b092a2832f1e440cb5403832e4a7c9128689271d065e40b8229209a431c02a80d124e2) (ReplayFast.packedGroup 6 0x7b4a0395491456555417c82f5045a009c493954f2aa31c1c6f9554f898a5582493d54903d2262422e8df11dba3d0c06484bf124e553c7b98f85026255441488db8aaab5524aa581ed020a07ac0f6955f045a5552ab0c45d0e0e3d1aaa4d5612a9237c2a03c50507f617340f583f10b7607b4279845d004e08b417a955d2abe552cab094071be1558616a82d91db9557eaaf82e705c63c12aafc5cd0b8616ec2e48e0f05ca4cbaaaec1ed0209555e77882e31c2d501e6ee8dcd1bb60b8c16b954aa6df07ac0f695568a0b1414a0381eb03da553416b82d91bb608ac0138641049a09e49b7870f1bd54dbe16c845f1bce07b40f582d71bb64cc46f18ddd26de019c34988871b1a00c424c955aa6df193c32483fb07e24dbaaadc1ed020a4bb416e8107286155669ca808caaaf09341158641004d28ae0f581ed145628b401355559386009aaa6c1eb03da226e4e1889aa813502413d82911b41502676082851b39285650a8293050e3b0250aced904f63bf244dc9bf004d221e09892ec8a0b501c0f585c307e207b46f88f010a0a009c115864b0ca23b7416a827b263e3d7c513847f110e28c44259329295a4fc47c286691f3a1bdc3ac877f0f91221e0f6869300ce221a282d4071e0237c437281ed08ba117c7a18f5f006e1a4c03385051dba0b54335827b26e2226c41e45059e02117c7af80670d2611747a180370c8207b4126825104f214147c282b31b72047c24c808d0ffe226e37e8887a68e0964a048e268a0b09e4780845f1ebe019c349845d1e8600dc6c283fb03ca07a41f884970cbe5534aaa887f110e4fec9bc8b950912176c25e85370c06218c44d850501e20b8c179898b019a2852aaac0670d2607b442892b104b21c4471382dd1ee6554e09880faaa9b11747a1845f1ebe125c35582791e02019c01b8db9057e047c1a5834d011a395c7ce880125fe42a2a03c1eb03da08b4013845d08be1904aa68df11e863d7c01b95531dba093413c82a5054e36e47c2811f094a016c343865f280e0232aa9c6410d420b54aa78f852aa209e435a555188ba3d0c33582d5006e117c7af89fd055a36e424c9550aa9f117c7af845d1e86125c514554d8b76173422e84f32a9e0b5c51695552a9a16ec2e6845d09e60b5c516955507d21b34aa98dfcaaab0b5c22e83e90b7613143868f3f0d9a3d4caa9ca390efe1edaaa8c05b01a1553e320845d2a9e0b6451684c51d920934153870d1e7d553e6ed824d054e55363868decaa9707ac0f68a151426009aaa4c2d71bb522e62f884211171549610f9524aa8f0d341255545819a07fa418c50d0baa03340ff88310e7d550e3d086c10b9d5506117822d05e554fe2ec92acaa7b4bac0239502aa77085c10e8ad4aa7318043cc81e70bb2218aa9bc45d08c213aa39fc5d529911cce399873f0cad35c62fe86011ae154d62ec82152a5154ce3fc88aeaa634be430c552f8a3617fc2ec82152a5254b697c861aaa57038c10555298826031c0ff55278c0231daa92c2151765548e92d9035093249da80cc49509464062a90c4a30942411aa8fd2652056129c936551d8be61f6c39b9518aa3709941c4537f8bba1c943d5937f259d546621187b2aa2f15fc2e754d58bf25352a81c5f92a0554262fc950887df10ec17dc7590c1a1f2217bc2fb07de0bda665c177199553d620f94f4917717549c388baaa2b14dc433551384be0e22a88c5db28c5543e12f800305e954363398250aa17182c3ea843b0f9554260ba9502aa0f038497555058bd6182c3e8862aaa07108c95a550188464bac2728450a9ff038410254f18bd653c2a7ec3d329f71f7422547738fb210742f587730f65539e1e994e6a9f3107498043c588320f1422554bfa97e23faa7bc4350fa6112aa7ac175040550360a9940ca9e710cc96d54d7882644843928835120a535aa78c7df260153ae2f087a88e3b052c38dc71b0a810b1638e82c4a8db1f64a3654e5878e112aa70c679049553163ad87c898f7106c9844c5d985253146358c5d07a231eaa6fc4cd0b5e185262ecc29298a31aca728c2918ba31ee18a8c1298bb53ac63e94c518d630a4a708c7b08362ed443a88f9120e0f8c1f294f118ba537c1c2874525b9537e12f94dea9e353ac63e94c518d630a4a708c7b08362ed4a77c87511f2241ca76c42d283553aea628c6b29d31f5c05654e78836112aa72c305088e10cc61e54e38cfa19e43db52f581c24bd2a70cc29298a31aca6e94df860a30f2a6ec41d29b71f7490254d98baa1b4429194c8a9af1b4c2f087aaa9ab108c98054d38bc222eaa68c423040d533e4818895299b146430a54cb82a61542a64c4af0999531e3ed9270a98b0c6461454c38f5252f447c54bf914a154aa5ec907283552ee13593c4a837181ca0d54b58a5a2202a54c3d31a91526e28686149163104439287a68af722c42bd54918fba02b2a40c907283551f619383588b7f16fc27854758cee5142a2fc7a928b735842635441895e131aa1bc6cd098d0d1620883450f4d50d63508270a86717b495a5429920e1efaa0dc6e90f7d1dce21a860b08961dcc3e4540d8e420d629efc4af0a094e361e980aca71301a408253879206225430a4fa1855e3e829b4c4350fae113299dc4310776111a434c7990e920c94434530988624b9e1dd844aa583107490252bb8d464f6a44ec89d0a05)) (q (ReplayFast.packedGroup 6 0x60aa50c6bb2735096e34781b504b550e632286dca7c707ac2c481a6a64b1a14357529f8cee3ed626f847689031e142404fa989da1b72590c36b149d28ae0f581ed287114161f485bb09be1e1436f84818f161eca1d4c33906d632da125c83f0111055e28285cd0b760ea46f8848109e63d0c1258db9008655245158156847f049425f8b2082af3d7c0ab8e27110e3dcc25f84951a19055e7af80431dba19ac11280411cae115401481e9015e04340308ead03e22bac067809b1022206459f87e5108a055c11f4a2b8ae20ea47cc932314553ca60918631836618c2125c3a90a0a12047a18df100523ed476e804d04963e1414f84a51f523ca43848f989e5355741788f291e013ea61d4850509023d0c0148df10b7617342798fb51dba01341258f85094a0a7c03f8e2725fa200497f8b951ee652bc7d4424b9e863ed476e824b253e12649918f5e849719cc13c82850536092c7808f230d360ed4a13529f9e86395c94f880125fe42a43c28f9ca53f047c68b808d1cfe016ca1d8f5e9f6b047c14884b3108a4fb47da8f8526463d7c02d849901193ed614884b3108a4fb408f84a525fa02343848e2700b23e64aae82f11e0112066f8802900a2011402795491dba36e472b8291023e120468b8e7f1f6a3e1445e883d0dfa4c9494f8089093e01647af94a11e014c960f581b103864f8c0d38f2306c216241bd8f5f16e23c027dac0291a2e39fca1d8f5f00b602240df8eac9a2f015c0da8088890337c4148880126524dc4a5694250cd23e1479187871f391196057810d01a50ea61d48505264a0b642e685bb0902119426284f3185512062828fb50752345c99282d903d255c46d4804f1b26366c09181f109022baa241c28f052636943c88db4890315c46d6823318ba04d4aae82dd05e2120c2408da12812096437f823a9a2f4c9416c81e9008a010468b95711c8e3a7409181f115d6027404d8bc3167e09ec147829303663bc47898f3f0e9e39ba68bc5bb0b9a0114279804100860b642629555098a16ec2e684f307d20fdc2b88d0d1c96125c729878506ba1e4468b555583d22f5c0f885711a1a55549c5cea1092e3aa2688c1e917ae07c4688905383d22f5c0f8809d164204947524d11aaaa01140218041271607a45eb8ca1142a159c8298b7d02be0584677873d1a21414e04d905316415556022804300821e149c5c1e917ae0fa42dd83f70b920d742b48cef02ce3442992cd8d008a010c02095490e1a37b4992877f1bf94c966e78ddb1bc60fa42dd83f70b9237d41ae85692ae50ea61d4870d1bda1e2c6fe4f4b80b607b408282f11bba0a14349955a87533ed4282802907523d2c02d93250e1a388caae82dd05e23bf4142869304b2556c425849926523cfc11d80511db14c9602d8457023e0b6401480af0e1a4c9479f8051009e3b647298225052208ec41e8841108a1f9440a93ed019e05540445325823e12643314f4b8ae21c347ad4f2980b21a24aad4e5b894e2c547ad43a987520a4433293f1108a4fb47da8505005207b49918e5b01a24bf402d80591c364c9477a4e5b8f0a0a4433293f1108a4fb408f82d90052130402d849901124e2c7a5804f1cb61e440e18f28a7171e449c554858c5214ba9c5c5bb07d21edc11985cd07ee0d5c9c581c30676521467784f3009e1e2c72f538b8f163cba260c78b1ed50ea616c850503d607b41d484c127164cc4026824105621e1468bc5bb0b9a13cc1f481e90b921edc2b4955519de2f5c68b8d110e4a059c72d5555898a3c4c7a58e47067a52163668cf6a71701fc15b8ee98f1a3ba2770d37927160232260c3a905b201fc7da84c128123b843bf8ee89dc31a542e683e90b761edc65486cd1942521427944c185b214141f485cd03d616ec2e481ed26620134339880309e6130477095470f6e15a4aaa82851de238fc78484c50a9a3442aaacca10d9a32a2770c2d91dda3c4c142955489830b641f483f7071e0a6c77043a985b23ed428283e90b9a07ac2dd83f703da55dc1c7829b09820ea4998804d100613cc770c35919421dfc2628f5287531a54a1385671c1a02bc1d444c19f6a0a9c260880583da4c92260d577023e0b6403f85050052383426080af1dc22004409880501a53b8602a829b00520234ab38364900b01fc25d81350a610ea614d811f05b200a41b0956910022014409933301a61314764804f1c7655ac1d4833d1dd21dfc7705577904e55da331c4c50cc555de3c88ec4898317342dd84f1027200042608b20aaeb0fdc2e4837d2a8e1c7aab9c54d067e33c242ad32910a955c6ab88051008a3672ab8cda900863b227dac70d0e0e3e243c58fb4aadf0dec9f1556d9bc612646f386a7168955ae0f581b1038606d47628e6506f60692ab4c11f005217342e185bb0b9255a4046805b00ae4b14a1d8e64aad3047c01485cd0b8616ec2e4956706ca0224706805b288a4b12ab3c1c3037a38ec732804f2876559676484991d99558eaae8134aac3015c0da943caaa707b4aa95555898a3282aa8c1550fe1501e13c85cd0b8616ec2e481ed280e0d94aa7c105265d501e0df8eae9493131461549278b0e0e1a282c1eb03da1414493822b26624dbc013954d14920b64aa84a498b76173427983fb03d20fc46f88f99280e0bd478082e5149203344c55407854e28ae3848f84924f14141fd81eb07e2) (q (ReplayFast.packedGroup 6 0x3962492c5cd03d607a42dd81ed1bda36d47b78f5b005655f424e845700b6143c49282d51db208ac99884ed1e7e2fdc5478a910186009c0268e5316462004046808b050a0a6c0d881b51dfa568478f4b23a5fe1fac0ad8468924b37b46da8f6f1eb655f4287849d0b9a07ac2dd81ed124a3b6499884ed1a192496287805b093a00ac0f6829109ee02340688f89100218b440984651c46556c08282f11df91416260873126463dbc282870b1f1114162608731264636d47b78ded03da07ac22f8505045a009c01481570b9a16ec49284ed1e7e201476c86bb0cf21b72402c4a3257a2012492c1570d761cc49918ded03da07ac22f8505045a009c260867726623b6411282d50dba013c7298db52afa37b401481e9097611c458a81391c462c8c575892500aa02bc232815b27a956d6396871eab671e446d255b18cda0fdc2e486bb0cae1e1c3bd871eab5f02349ca8490ab5b013c72755ab9c9e070c78d55a99df2128c778548380b2520c24855a79eee128c7a34505a6461412ac3c72d0e3e1dd43d952bda5e24af2ac2cef91de23b0425f93f185aa3432282c47d09821cc40f581ed1bda36d47b78efd0056047c14280590e163e242828f3f26623b6415d82d5161e04e472d80d10c5a556a282c059050a047c01584bf0946023440087ff25fe1bf49bc862d11960964ac28e2289831cc426085051bda3e246da93f12b0e4c6c77e828500b212444259329263e28ac027804d1e7e201476c5587a7e21cc42828db51bda047c2608f8907f607ac1f881ed263a0be471182e72b0e4cc476c82d5026a2c5aac3c7310a0a36d49f883fb09820fc498e82f92b0e37b47118f891ca63cfcad3931b1df9569e22a80af00aa00ac113849110961fac43081431cf5567e09a8b10ab0f09e414293631df94fc639885051b6a37b4260815707f607ac1f881ed1eb6567c17a822d2b4e117433b933109be009c027958727e1569e7ad8db51e7e569624c8c5cab4707ac0f4804d0696077c0c055a1aade39eaacfc7310a0a13047c481ed0a02041471153f19ca63b6416a8291044a016c22b811f00560fa40f483f71f1a0d74334833f29724fc46778bd102aa20f406287e4aaf70a14ab6cf051dea55962808e0eaac716a495c555d9e2e126478953b385ea5572413c66d07d216ec35a86450f0a1e2c3d986d88d1700ac0188de28a0b055c282868b2af613040ab85050d1619b41fd83f127660bd417c869b104e511435a82ab2ac61e2c62e956d2aca0b54acd8c271e5f1104797559b9d3a1264750556387d20fc422353b38982567cab1955d07d20fc4acd83e907e22c5c18a93b31621567eaae959d826a5666acc830f060a2c72accd599162d566eaaf869b04e60aac223559986322c9a9b3d5911e69349624086de99bf19ac06846b785220a6c762468b8982055c3368d8d09021b7c36d86b70c8a07b40f586510c9e009c345877f1b91200e9b380d28d1736a46de83fb07e234943458d8f05f20b9c66f468b897651146d6868b10060aac35a4803ab320a9c40155999b4a3704333803708aa0fa41fb8d9d06ae089416a833b074a33dc41e8845119e21fc391846e99bf37041f483f704e60a9c1558d9d1b4a0d5c16a833b19bd34966d48dc10cce36f41fd83e907e216ec1fb85c91b420bd4172955d1b1e017cacd804d2b32364c2b483591a4a3692acdcda11b3a50249f886ff0921566615886b49a4b153419e8d2490070fa41fb880326de01341ac5597876a0d62abac78d0f0e1eca260c1570d7655d4260448187d216ec2405595805e00ac6ed55938dee1f3ca6255758cda1b6c34a83e90b860fc42dd86f70f9e1ecc3b787c8900b0a4425944c182ae559c3988ded1b6a3cfc015957509823b64259866b108a4fb4ac680d125fa016471188051df9563624c85711eb513062608c5caaeb1aec13c828505220a6c77e8ed91e3e08b4350867926de55d40098656ab031a5437b557f8eea3722260c1ed03d64cc42b884c11b6a20e63c58dc8898320e424c84c11eb520e679f878b1ea51cc60ab8c5d10721cc4ab395798ae252b4252849f2b1952b66d684971b511cc60ab88390d7631740f583f70b9207b4a03845d0cee4cc4abc8d8d1b3a36c416a8035052652b424d8125108236b440a869f162a47f46c781390b0e119449184bb0cae11cc37087310e3d55e60f681eb18ba501c9988839094e127cabe8deb00023d5c16a8b1502722bdaa03d407094a129c79d54079b6212846d4483990723174ab984a72b0137d668b8e4e907331740ab95932ae6129424f94071bb6378c6f3802f0cee137c41c8473263a373c2b095791b9a37d402a94b9036206d4abf5407853e0fec1f483f107ee00acac7931d05f21c2476f8f4705aa52b433b84df107211cc4228e590ac24fb47d6835d280e0cfc64d5589ab122f12ac9cc5d2ae607b40f59331094a1c247a3531d87f60fc40f68105263a2d12ac8c5011c2d3abe3848eaeab1f1c247b0558d8ae23cd2ac5cde32acf19dcab35589a6360aeaac3c56108e5561616e955cab074f8c73755818e123ddaabfd3e31ba555f6095811f1bd555ee093811f1bad55e6089811f1b9955de09f92ecaae71c246de55719b5a36f427b8db0aad71f2437b5569852652b2ab3c4df01253ec67d886a10d3a3c2a7d8cfb10d4a3c12aaac05b091152be0f581e9009a) (ReplayFast.packedGroup 6 0x7ac0f68495107e011451580270ca21becaaf8a1305aa42aa494c8f7049604140618157125224ac31989fd18ba126c548c4951e7d2a3e59b8af1019a2c7a4fec1eb03da01140138c5d07d20fdc24d94751db215842b182d51f1a394c1ae833f142d24ae1fd83f1276524a623e87111bda11c423449258e2237b247bc1570b9a16ec22e86410c9e3ea2444c2d51d9120fe27c8e168e9f13e46e6424b820a07b40f593310b9a16ec276822b0186010c013850502ae092c6f18731892a3172125c1ed03d608ac0218027266219e41258ef1008607a474e8731055e093c1a58e4703e2261414387911e7d1cc674e83e907e2111c789844113ad141622f8de71e6a092e25f89de820b030c0f581ed04963d5c22f810506fb08ac0218026820b041477c800104f6141475241059bd64bb470f810d0209092e6f5824b02463a92125cef91bd6030c0f581e90b7617240f6824b06fa0a1c13d82831ede000478d822b2662010c9c8844f004e3cec7278f7b0ad215344d381f11d490df606181eb03da3a94282822b2662010c0138f3b06fa26ea282cdeb018607ac0f6800105aa141444d462d83d607b44fd89fd004d14160f48041013a393c260c1f117850df61598f6f04b7125c62e424ba5da041677c8deb01860fec0f583f103da0bcc70f82e3125624a4013804300020b5458b40c387f60fc40f684c10a0a030c7ab883f1eee092c17a81050a02387a125c4c1018636c42828f5700b618b4abe8deb0e6224940f581ed045a096c444800105aa0df41558f1b04961d3c013845d1e76126466f474f80b623dc02784991e75092e78d8e4f2b56092ca12437d80020b547ab825b0b861724547874f06fa163c73b8f7f0aea3292547c00105aa0fa41fb8f1b0f0a3dec1ab833b193523de16a808d01a2200433593291e765094ad6488989821cc428289250d3620fc1fd83f1054e09ccabb82f884b7016c0f581ed04f20a4414d80011e364cc49c8874f06fa3cec7278e771efe126412d483f8982141439889250c6711c40ab40c38a1e030a234c4691bcd18b60f581ed2b2a4cc434540c382ae1cc42608505124a17340f585bb03da030c3168d9d266213b43198695045619b435d86f70db20fdc2e485191b921eb43e187d10e3e2ac432b462d818618b2319c6331b5918b62828dad0c5a18ce27b8dbc8c5b08cc0ab873109821414492866d0d761a54a3286db26ea18cc1f485bb0d6a55d415b44718cda11c2061c1570e62130428289250cda030c24e870b1ec211c635d823789021b6a061c4c12afa1cc428289250186379c11b829b0f22377a234c4f71be508de0f581ed046e376c998868b09ee37cc27c8f4b1b9908de02d81570cda00bc046880125fe51346f184f71be61aec36d86331bba13e4349955b1b99030e39884c10a0a24940ab85cd0b7600ac2348805018613b479a94651795030e06184690522327c686845d098255f40f581ed046e009c09f8922846f0a4401584c12afa14140f4804f08e22c7c5ea8d0f027218b4725816102ce024441f82368c5b0a4401581ed00b613dc068808d0c5a20049948237020a556c0b38e3f1cb2097c995446989821cc4282892502ae17342e185bb0b9211a4962802b0cda13dc76f86bb28ca1b6c9ba8633164511a6061802b098255f40ab87310a0a24942e681eb0b7607b499884ed08d2222413c82a71dea016404688010ffe204c37e846509222fda444cca1053620263c88f1688d313040f681eb2662030c015957d0e621414492805b11ee221444492ff1026202423280d5011a022c13c8285053606c427b8a9108d2150c0b094af151d2a467a38a911c2d2a3e5478e3f0ace380247bc05b0b9a13042dd81ed03d64cc427680c3005655f43988505124a055c47b829b011a13dc400881308ca334c5fbc2a728ca2fda669c5cd098216ec2768cd29523159c77848f7805623dc3c88a9097ef17341fd85c307e216ec2e481ed05ea553a5e5c4f71e8d2a4602d802b19420a147768bcb1002022c5fb887b102a2a425fbc1b103da07ac9988f1326f211a431685432aaa52bc2b58e43034e06d47354bcb90262a462328e130ace13dc79248f780b609e415382b11dda13e4349955b1c25030e01584c102ae1cc428289250cda17340f585bb03da0b5454888010ffe4bfc9bb88f717964cc4276946517ee09e41588f1700b6030a5fbc1ed03d64cc49b7804d17ee13dc78b8f351c96551c8548f6497ef3d1c5478f252152551c7d64bcb8b9a170c2dd85c9258a3b1402d8b2305561d3c1be8e650d1e3b92591c05b28122f2a47bca910ffe1bf440082d5005613040ab87310a0a2494336829b11ee2c8c27b80c31dbe1aeca3286db26ea18cc5e5cec109f21a4caad8e0c8c6711741f485bb07ee1724ac3939a818713dc22b92ff005617340f581e90b8616ec2e481ed266213b4a328f4726f218b431986671f5a13e4a01932f1cb2556c78282a701852c8e97f82d50b9a07ac0f485bb03da3b3499884ed1e6a519422a93791ec218cc33384911eca3bd4a0182a71c96030e5e580c3164523de14d84c12afa1cc428289250b9a07ac2dd81ed00b6016477a8ecd26620a9c27688f695230b54260957d0e6214144928a9100b6016402b8ef51d9a39cc153936f0e9e013478b8e4b0536070c0484a9180561304abe831501192a3e76f8f252722))))) (q (q (q (ReplayFast.packedGroup 6 0xfc4443857105e618c6156850a8c5b030c04f83e907e2554c6e68af905ce0b8c6f98ddd165e159e22395988a17378c6f684971bcd11a60ab80c308d2027c11f8125013a14c2234c1eb03da11a4260c6410c86009a234c1ed03d611a4013864f0dba055a25fcedf0a023832234c1570ca21b7211fc677008a3ed2092c23f024a027c0618469045608b450a89fb111212fc16a8887045a37741f895411b9a0b8c4ff44bf8c9608ac98f84bf140911a606181e908d2010c020850b0ace13046ed8e3b03e22ea2260c0c308d2142c605804109820b546e744c18ace142c234823f03d213046f1862d18ba125c6f38571263a201c6e6462d847e027c06183fb07e204c404d8dcd18ba125c6f3857127c637cc17c8dd305ce06cc5b444c185aa13022b3c50b018611a411f81250ace375c74e82d5193e4e2c2b88eae8acf010c747450b818611a4021823f024a317450a931b0a1511a611f81ed03d6009c4dd864108be04940618287053a28ac0548c5d0a16093c2b384971de211a478945679dea11a478b450b85262f2c25fc4971d9911a61d99426889f4e2c74e423f8186113c522823e889f04946f6822b002208b476c8a1505aa18b211fc1251bda027c061815703d607a40f6823f110e388c2278ea908d2142c76c84bf05aa394c4c48041004d142e1fd81eb03d20fc40f686790086093c515802706160c7c4c5899905e6207ca1344bf821a285476c86a1051e18c478f94b31cf511a60f894731ca5113e0928ded018607ac0f68ea9089e07c472980411376009a227c1251bda030c0f581e903da261401380431db20b545e1423f824a37b40618157047e11a41fd83f105f2113a234c09f110e030a227c1251f12027c061955326c6388c2808f5a847f3e2479f83fb03d60fc42dd85c903da3bf417a82e5047e285414186790086093c78f8027089e0d2c7c685691ca61534525423f83d607a40f68bc51402009c0208ea903e2394a092c09f0186055c1fd85c307e219b435a86950d361a5c51582f50f9a010caa9955f024a32d464c86e91be60b5476f412587f60fc417a831519d21ba476f827b1e0904163ee844c813f030c0ab85cd0b7604141168a4509da11a4350809f024a3dbc1568925284d04960618105045a027c23486a102ae07ac0f68125284e08fc33c8043049e009c4dd829d076a3c6a11fc09f020a11a409280c3045a291479d81570d7617342dd84ed0b9227f400082930c5a32840208c9f08ce1b7465186750ad104960618105045a291404f8deb02ae11a435d85cd0b7613b40f581ed05520a944fe8125004e190436e412580023c6c1f481e907ee010404e8e4f06aa414c19c8bd101922c6204fc5cd0b76030c082822d148a13b40f583e903d20fdc0f6850b024a159c13c82ad05520a9425f845f004e010404e809f06aa2a3c11f84a11112391c5758adb02be2c6211fcf3f1db20b5411f44bf8e223cfc76c8f5b097e00dc16a866b26e212545fbd2f126f12ca624d84a11e69159e3888157020a17342dd80c3045a291427684690d42509c49285670a1607ac0f68f3f097e2ca422f80270086010476c8e5305aa3442594ce2309f23d6a492c6a10d76170c1f889248a17041423486a102ae1aec2e685bb018608b452284ed0b860fc428594270e2237b4492c66d2b261b62285c0c3020a0ab449244698a1611a46f68b238e1237ca234c0c3020a142c59482a517ee4c6c2348b2315e111a62e680c3020a16ec1168a4509da142c5fb931b08d12ca62858b2917ef3ddc3848f6e9653030c082850b165208b4522931b0b9a16ec276846897973cfc1498ec888d311a45e584bf1a1a12542508f5a97972f2c79a4bd58c82193c36e4b29966e2ca44fe4b3780864dba595cded05aa3b62594c92505aa47e2591c2d509ee3b7a4fecdeb05aa0002444c8891bc51d3e3b083868c67083c4a6450b820a1a6c06182ad23ae055a282c16326fd046e7978ebc820b046c082892a849727f4aa5410582364bb408d874f0496030c0828b1515e21412082c11b01860414125874f0c6628542858e9d1d522c5e2508c5c8a17142c58a8af18b9a170c2dd85c91bce0b54962450b83d255340208b15013a392c2608de68a0b26fc522411b8e9e0fec12581050186055c1f882f302361414aaf90f30a1600d416a88f72ad22104422881510fe2bc45ca955695e319dc02284770976119470d8045107d23de71182e31df9142e76082e31c19141608d83f107f60bcc3a7824b0a0a192c50982d5263e3b32282c105023604941f883fb05e61d3c12580c30b9a07ac2dd81ed148a13b447b8505004e142c50a89fd05aa3b242508ed893fb2c5c04e8c988a1717342e185bb0b92142c99189fc948b07ac0f6845d008a009a47bc105023604941f883fb05e61d3c12580c30b9a07ac0f485bb03da13b42828027148a23da4fec9fd1de9291650a85cd0b8616ec2e493232b0a27f613d92c491ef2a3c04e8cae82370fc41fd82f30e9e092c08280c31bce37746e68ddb04f6046c17188f692531f3c3d948f78a1620fe515931e8a1717342dd804509da20fc595850b165120fe04e8caf0a1632c23a7c10512521d3c1f883fb12520bcc2e688f70496041406185bb13fa2914276883f097e4fc45784a4587e20fec17989fd03d607b40228a2b004e194452286fb2abd2bc627c8e0c93fb) (ReplayFast.packedGroup 6 0x7a42dd81ed002654dc07640c5818a3172087c2f305c60a1460640c5818a3c040458df10092043c029837d1b72127425384a3151e3d7c7c28f431cfe01d4a37867b1c4e395c08a802d0fde09e41588d17272e3c8a3f7c67307d20fdc1e4c79106b2093a1bec10f011637c4024806f1ebe126c7c2812185664f72087c08b1be2012411581eb03da4cc40878026818b07ac0f68c5d018a36e4036837d2662043e22f8f43092a3d7a062cc5d03d607b424e84a31ebe3d0c03d9330811703040878e27018a022c4028f00818b1fbc5b48db90a1217342dd80c109e2128c46a408b96d236e402c82530fde00ac090810f1c4e031413c828914963c8c9c88e57079201d40388f5f1cfe06d404587ff26ee1a3c3bd8fa287931fbc9c88e570ce62da46dc802b024207ac0f693311e863ab40df808b10024bfc85495471f3903163f78b691b7204840878e270a12030458c8f8502ae00ac02c808d0ffe4ddc37e880104a6089c2e685bb018213c40f4807500e23d7c73f83c908ae1a4c5b884890562064460a8ba9018a1faa58ccb691b7204840158059011a200497f87ef0a1217342dd80c109e22e5446ac37f1e851fbe5b48db91dba1fbc7c284a7053223547808059271d23560878e270182201603981568fdf3b744028f4318ba19c422e8b691b7214242e685bb018213c42e183f70b92127458c847710be3d7c46a800b00221a643f7856123d920165b48db9005620125e1c27f01192da60878e27018201a40ab437d83d607b41be410f821e36e427d84f91f321bbc7af410f8182043c04f807b165f13e47af410f9e02043c1448a4b16371e44791410f818213ec7cc810f163314242e685bb09e2127425384a31ebe3e147a1867108ee217c005859323f9043e057810f00aa3c0497e8aeb8ffe0b8c07a4a8f893a129c7af943b1f0903d640d80f494973c041468f849453127472d4a05a7923b724fecf7709223be24e4c5e5082e1ea24c5c2851e1d26160dc948291e708fc0378e17092e386a44dc89b103118ce31989d6913713ec443c4f91ec120662e685c30b76172470f932f09ee386a403ce23050e383a318c1eb03d25012241c29b1dd90f267808e7f1ebe3c8c7b98693093a23ca091c09f0246363c0398da100e2365c1e488190c620ac46d283691b1a120c6dc82d907d20fdc1f8838301862c6c07c8ce1061e111c67c46319032027c00581231b1e01cc1e484830c6236e46c680751b5a36840388d971b3a0adc11d883d0dfa201c5b84819813e002c0918d8f00e60f2424186311b72363403a8dad1b4201c46cb93dd1b3a08ec41e86fd226e2dc46d2880786e61dec6e2463184f24f74a0444838792027c0918d8f00ea01cc6d0807107f60fc43188dbd05ea0b94abf84828c630f2404f81231b1e030c22786308cc71f0c0c546318d761a5437d80711b2e01cc6d08da506d20fdc1f8838301f22bf2227c01900361a54ad843c9813e048c6c780731b42030c6c683c905ca36f416e8db5050e01c46cb80750016113c3868db8889f36b431886bb11921bec34e8dc48793363c0398db500ea01c422782bf079203e43be84828c6336b424d94ad253e36c2241cd971b4236b42e183f107ee17246e2838d0b1e15d41b98d2a8793363c22780731b420a1c02980751b5a1a4c12c870d1b72212c99495691b3a19e40388d97001607a412883c90696364c6cd81f103662b52227c0731b420a1c60680f915e9092e1c1828306d232b2091c09f024636b403d824a824b1a7ca0f4123889e092c09282e71b7a1a8416e847d08ae363405780c3013e002c1f483f709060a8c1538db5024619fca28867b0ac618b61ac8250824711f46d494ad0245120e04f80771b2e3634029800b0b9a0fa42dd83f71b3a0b5401a84831b2618b46d282c128de36a43c284711b820d5c6dc84f306761314677462d84f207ac0f481df0556060c6da85430ac652b49f28da8890700d416a822504f2050c3f2883d2ad250946da82ab1b4911a625e8866889f049407880c3026a366c40382ff15ed049604f824b01e2363406183e903d20fc40928261026a366c4038ae9090607c46ce8d932b46111c6d2844115fd04960788124849703c41fd83f11b420bcc1718125818604d457c4123a83e198c6dc40c38186027c0938123022e36340348dcc8187027c6eb810d023e38240348d9a813f055c061809f047e04940f583f103da092c115867900860a941598251004e117c23483c30c5a142c091844e8c5b29d418b8a2888d328ac1fd83f1123e04c4179941f2abe2722125c46902ae030c04f823f024a07a4316863118ba048c125881905aa221c44d80411c7607c4574489b8186027c05285a10a69221e16a8131013a3834515931f15e2125c76c84710a023b7a40cc1eb03da2bdc04e889a8497048c25d81570186027c11f81251d922224443803504f20fec1f88e1708ca206442295691e7e0ab41798ef105c6092a318c1570186027c11f8e9d0186027c0ab823f024a09e4234862d097600dc74782d50966210440a84650c61249601e866b17ee12ca318c8871c1118b66eb809f0186317431895531b9a249408b862c924b030c04f8c5d0c62554c6e68157047e049404e8a2b283e4c7c6f985011bcd18c60ab80c3013e08fc09283fb07e2249417c82f5263a18c2492c1570186027c11f812507f6)) (q (ReplayFast.packedGroup 6 0x113c14d8f24889f045c13c86b70242048c138809f090601ec3bd80730a02113a3bdc29b1e2d113e14d8e1284e31dec127c24f022e09e435b81210246027c03b807900e2120c227957a849f093c35b82790242045c091869b09061e344c5424f8d6e09e4090809f001619b412781170246201c3c6844f076a262c1fd83f100e60be4138480784f219b435b8121013e002c127801b022e048c11583fb07e20fdc2e48387090601cc13882f90d76195c397871e89070a1424141218092048235bc1170d6e367408b828f2b651ade1488ee90d6d1fae40387eb11a9201e6d288071b6928ae0278630942b13ec6de4a05808e04da174c78905d105a60b48f2491b7375c0dc8dd291ab3c7c14c8ec48fd70a843f54807852e0a846ce47eb9b6a0a5476c44c189823dba0b4c5011c25045e3f5816907f60fc4515806900da0bcc403809511aa384c776811705c62be246aca2b100e02540b483f707e22c6c036838300d21fac1f48447151e045c57f839715f9201e515806f00da01a40b48a15140a201c46a88db0a023c141458f8891ab235478f4a05945601bc0348a1502d228147098f170a023c92502c5c3163628ac03785c904f2475c34b858f140a3172547c2831c1d285635d83f1145601a41fd806d05e601bc58d85c30b921bec08586950b1e31745158a15047e01bc0b48a051e3e3c5c24b8f12940b28ac037806d16361fac46d8a0508fe06ec5b04a1587e228ac03483fb00da0bcc037800b02d209e40908a15151e43cc44d4a8f9df20a0c78d4a2b84f2027c01f80a9013e00fc13a8a2b04f22cdc0f581ed151e009c11686b514292a3e3f583f102d20fa4223845f18ba2a3c23f8b190b2e27a2547c169151e3c5a58dc06b013e00fc13c81d701512c660f48a9193ae260410b89ee8fd71fac13c8a910d36475a548ce9302d20a0c74b4a8f84f217342e185bb0b920a3c59b92c4940b0a0c73348db85063bd246ac29d050e3bb23f5c1691d2e0a74754416983c205a2073c4e501cd13065488f5a82d305a41e4c00b007e027a175d3b115ad0ba63c787b284eb07ac0f684c083eb07ac0f6864f0ca2009a0b4c16903ea01b43c88a1483eb09e405441f389f2388a0b4c279024319e4126410b8d3a1bea062c2dd1631026602d8031011a20043ff84ff09fa4bfc9bb94692aa9022e0458f73018a002c0908f4318ba2c6c78080991c4e01d403480711ebe36e473f849f1f0a5234338946f0cf637c4a288e571f3a042c0158543028606d476e827f028b19a419f816881332c6c7808c5d02423d0c06280530016022c7b980991cfe01ac03c8db91ebe127c7c2948d28de19ec6f8802b0212042c3c888d4821751bc33883e907ee042c1e4410f8f220d62085c3e907ee0ac41ac8378813304847a180c50016022c7b9810b013236e4017802b1dba37c433f82748133042c0908f43018a002c0458f730132025c0998df1006a281204cc0c502162da40908f430016022c7b98a8f11b637c404c80331795042e0908f4301163dcc085810f04f22c6c780822702423d0c062805301163dcc6c281e507d207a42dd8b95151e37c40578ead123a2ba40f981f103ea395ca3b87b716162f4404c8db9178a20043ff87eb01ea051417582e910b624143d44bd181163dcc0908f43151e37c40f48ae903e2395c062800b0c612f160908f43018a014c0058bd0972b043c58d81211e860314005808b1ee6025c5e28b9497a3022468b81b1179718c472b4bc5a91a09d433f82ba972b0314087809701e204d2087c0f116363c040908f43018a002c0458f7307f60fc40878db916d2236c09982f305c64f24aa48c2091b7063458d8f0102423d0c0458f7303d20fc41fb8a8f015637c47568ae903e2395c0ed8f230706236a5b4c1211e86022c7b9810b820e2a3c6f8810b1d59043e0788b1b1e020fec1f8810e963731740908f43018a014c0458f7300e601ec03680771c4e3d7c6dc8e7f093e3e14a4686710d3651bc33d8df11cae3e740158109036a1ad415394b91db92c6637e825884af4bf405780f50ffd048662e81211b72129424c80311f0a3d7c06280791cfe006c00584eb1e0201d471380531636055e14282e3037a0da41b2939504ad0486062800b00d201bc0358e271ebe125c7c281211cfe022c7b981e903da055c6f8813301c9055e76e8ead03d60fa40f483f71e52395c0ee8183030215943c88356818b055c0628f8501163dcc0f481ed163204cc6dc8c5d094a3d0c02584e101d92c660628f8501163dcc5478f43163200fc6dc8b2f894a317258cc1e903da0392547c04b09c2039a062c15701163dcc0628db9264652347a195a51ebd235676e827f1cae3c8c0e1808910021ffc99486fd28964eac7ce87711f451fbe099837d807e029a062c1e903da027c099803f01c9022e0628e27165e0df40458df100961fbc037883e8fdf03140458df10a1204f43f744eb83d607b4116807b004d0df628485bb0b9a13ac062808b1be20df409e81e903da00fc076437d8a12022c3f78df0818b031476e808b1be214240f581ed06fa1fbc083812d1b723ab4017829111aa01d458c8027045a3c0462e8a8f162a39fc4c28f989633022c6f885090fde04b46dc804b1e86292e2518c5c91ab022c6f885090fde04b46dc8f5f100b127462e47ef8b9a07a42dd81ed01d6039402584ea86fb) (q (ReplayFast.packedGroup 6 0xe04423856b06c250f473d424f836206d49f18e7a83cb041c08992ed1c450766089808c832307a40f680ec8217139407640fb85e203ea062c4e509d23cea04cc12f020101f604f807d00e602643bd8117013e01f403980990116093c35b80c5021600ac591410b813e014c0618117011a1ffc37e84f50dda027c02981170d12030c04687ff0dfa4e649bb880107f60fc403982f500e203c4005807f011607947b08e811b0e115c24486030ade0644080813f0a124a7c8308f46818b027c02980c31bda3bf47c4802b2b5d0266127808b0d6e01f404586bb013e01c4039824f00a6030c08b80c50132379c77a8e73005602343ff86fd09ea4fcc16e810b1ecd026608b80c3013e014c127807d00e601c404586bb03b20314005844f01321a743e18dfc889f022c35d80f1022e00ac04688010ffe4fb437e937711ba113c73384f505ba042c743949327563a143c48e6a889f1a1c244860308ae142404586bb0dca045c0f2868f0ade113c27a8b7105ba06440858d8b20c24a7c7a7444f8dca022c7d88f0b0f863c3a062cf5b1bda3bf473d802b0d2623240468f910ffe031408541d981161aec04f807d00e201cc127811703b2113c2418f5b1dfa39ec464810b1f21120e127807d03b2027c029800b0186045c241885127da0234048868b005600b40d886311b9d120e08b824f00fa0764227808b0d76027c03880730216120c77a8e7327e63d9a241c09f00fa01c403981170e223be473b88c91efd113e04f807100e6014c16e844f1eb63bd424184f4889f027c02980c3089e37b477e802b0d2650c2227c09f00a6030c388844e8907027c02980c310a24fb404680910056236a227cdeb1df200acaac84f483b328a47b7849f1ead02666f68dd31bba37e424f88c880fb093c04c807d03b23d6a12bc5c307e20fdc2e4871f0f5a1f220ecce1b022e379c04581d925fa1ffc37e92b11dea19e404f800b04ae563a0ecc4a71eae12941388f3480fb022c04c8679049e027c029800b0186045c241849f00fa01dc0ec802b011a1ffc9f6937711ba13f422787091c51113e03b8e050dca1c4422744fd813e01dc0458679001613e4280844f1d02095e35d86a104ad113e029808b0cf20064347844f09fa094c7d8811701163cec7bb8f7f0d761c54a498f7a89fb094c7d8800b0036022c94f8f471e9e1aec37b87512735113e08b8ed683b31a1c24f8117011607946bf8dcd089e20043ff92ff26ee122427e84ff09f237ac94f868b2932378a03ec09f0016022c03e868b0056373427c929f1bd501f61f883fb05e601fc04f807d0d0e127c02980c3022e022c2e685c30b76172404687ff0dfa4ddc244856b1112383c2488b71265e0d8435d81a903b2042c71641d9811a1ffc37e93ab03b2384a444c49f013e014c0618117011a1ffc9f688dd0dfa200497f83f107f60bcc0058117093e13e404585c307e24ac4ab68ef90d76040c08587c929263c243d6929f0db23bc425d88078cbe4de2241c09f00a6002c0618117011637b4711802b090602343ff86fd100e39ec03b8efd10371a4c46548079c46027c04c824f00fe063403e808b001614047c486a10d7619e412bd36d04990266127809f00a6030c08b808b07f60fc4aca86b7011a2004994880704ae0b7417982f904c2026476c8ded05aa302a04cc0c3013e014c08b9595011a1ffc40d80991c1a4ff46ed40998186027c0298661022e1a1c04581e5271e1c446bf8dcd0132562c6f548079eb62bc445e8ecc84af027c12b807f057609a402981170116093c35b8807111212fc9c78b229113507c0454807813e01fc15d826900ee030c02981172b2a022c12786b7011a1ffc9bb88012652006476c8ded1c4639ec25980d10a021a3c79f86691f123e445ad8f8c8d6f027c00586b7093e120e241849d1edd1ade7ad84a7094a3d5c79a95672b1d120e24f8499253e3cfa12bc07f0186045cacf80c300fe04d4241424f8186027c03f811707f60fc403d807505e6093c15d825702722c44241c305161d095e03f809f00f6093c15d83f100ea0fec17980530016045c0458125253e095c77e8ec11bba120c7784257813e014c12b8f891dbe37cc7a38483894a4e3a12bd595013e014c061849110a24fb404686b705da326444484a51655093e1f8809f00ea0fec03d82f300f2014c061807f0116093c15f8257024a045c24188071c521c247114807889e1ffc37e877b11a6513c7c4477b9dfa1c247824483822e022c138868b0d6e120c2528ef11cde568c4698e4710a24fb468b44838d6e1a2c6f68e7b11ee120a35bce23094a385a12bc07f013e01ec12782bf00ea01e4029800b0186095c35b8e23094e387a35bc07f022e022c35b84a7280e39dc6f58ef928ea00ac05782e30ac603d472787ff1a2d1ade6f68e7b11ee00ac241c0af01ea1ffcad18d171ca5095e03a807b00a6045c2418ded1c4623dc12b4483822e014c03d807900ea1c4470f8deb1df2113c0578aea889f024497e88da849f027c1f8807507f601ec17980c300fe045c127955f2b3d0a6e98787a884e3137c1bf424f87e2027c03a83fb00f60bcc092808a822f022c13c824f022e09c433c8121013e002c1264271853e0a4476c4117849e045c13c81231b6a04841498d9c849f09e433686b70456048404f801b049e1a5ca1682790d6e048408b812304e2) (ReplayFast.packedGroup 6 0x52b241fc40f255920e602f934688d706dc235471588261c522e6c42d0b9912fe21084be8903105c24047ef80de1fba413c03d289908a60338228904301e49f148198bba22c2405c41d29ed202601d90a8887f01ac21f47f38be64a8a3e1c28725611a3e22f93d28693019434742078836081a0a4c34902911ef620e94f08f5b17e4a8c477b80f63b4a1bcc05106f11c662ea85230c351c562f195448d6f0c9c0bf95968d17105c2f2882d257e07f4a0687e68cc717740b0841703f918c612f93c48b9b18148ab45b38c1610e43e4444f8bc6113a2b3c0e11995142e3ad838689ff17f448444fd8a32087430e44f58c324d2c3de44eb886e202a260c4af0bb616ca25fc7390f6112062f281fe88e317dc104444f819207fa1e4c75728550e0633a94a085a700bc33088f48293052438c42ab80b213d212bd2ff2652239a127c06d055a51ea11bc03d0cd64fea0fac06b028e073c0d541f38d3e1bda0f2c49f094a3cd20acc33f047904e617682fd1871048e26f86d882370f3c15b41178cd604e203ec66b007a046a014c02900fa01bc1e4883e8187029405381e1057100a603e8029018636d4a2280290116030c6da81171b62363c2388a14822f0e0409140c398ba00a4091808b02ba07a40f6940709ca03b4014807d001615c4ab9407d8052022c0ac807d02460574a568c5c80fb0564045807d0186027c0ae8c5d16523d5c24b8f3a818701f40ac80c30e223d5a061c15900fa01a40618e1f01cf126c62e40c3822e056403e806d00d6014c1e481e903da079460980e7012e039406141e588ae045c045849709363cec77c8e770cee4df40ae82272562158c6f5884b10e6393a073cc13012e2c0203ec3c902b201f408b808b047e039c25f809f03e601b40f28ef51bce1a2419b41f380d223cc62e41e580da1a1c62e84970a160cdc778415980fa00a408b808b1b6a3d6c1e4815901ce12fc04f8ded00da01a477e8e230d260cda0acc07d1eb600a46da808b1ede056404f815d098231720acc06903e504e601e8158823742a419f87f282171a4c03386fd274d01f6045866d005201f434d86b5055a20e203ec08b0b860fc403e86bb0d2a1de43c5956a80fb022c1fd83f105ea01f4005810b0272030c1f483f10236025c15a8566823719b408d4139811619b403e800b021607a40f680e5012e046e8eb8645046d039e09980e6821700a404581e903da048c0859570811300f4335937080fb00a4045809f00fa00fc044957080fb022c04f866d0052045c0fa84810f161b64272892b07f60fc417a809f03d60fa40f695712abe00fc226807d056a046c5208a43004d01f60f581ed13fe28040134029811600a462e825700fa04e434d866d00fe0fa41f886b509020aac3c58449049e01cc13081e5018656720f2c3e907e21e2c224815d03ca5574272852f0b42566c08d81c516b1093e04f81f50db2057427281e48273022c03e8471011600a462e825705a60fec1f882f500fa01fc08b824f03ca0574a37809f0186014c227813900e213f442893ed09d600ac0168dce89fb12444fe849d1de913ae275849d1c96345c73944eb9bea39da227c101113620642808f56849f022c0148c5d04ae0b4c03e8117253e093c25f844f09323bd4a41959b038a202225fc10701ce030a227d367125601c422742d39ec2126424e8f47253e3dda12bc07d08be00a427582d3013e01d404583f107f60bcc12b955f018601fc1f483f10f161e44224813502362c9a169c02901160b4c083812b0226039c70f807525d90b4e03e94450116117c01484eb00fa0fec1f882f304ae00a4045815d00fa12fca1d82d2897f022c018824f1e76385c27d8f4685a7117c01484eb18ba022c0ae811705a656a4ad39483097e128c27d8e16897f39dc0dc8ea485a7022c01482d2889f3bc474e8f47130a39ba169c1e903da042a12bc699283d093e0f481ed253e042c345416980364e920acd37925e24dc2014c00b013e0124023804b005201f408b808b07f60fc40ac824f0d36095c22784fd05f209cc15582d300b605a42e6863109fe12fa318d5911e8d1736005809f008e39642808e0089ff06440e193ef10890b4e79a8e4b1d9a386c78b866b02260b4a27ec07d0016027c97680df1a4a022a241c2171675113e005809f009607941c0c4e51a49095e03e824f0d36004c045866d0d76095c9cd424f849e05640088013011601f4336844f00163bd4782892b2ac9093e12981590022004c045807d0cda01fc08b824f01120e04227c6bb0d2a195c12bc6db0d76004400983e90b761bdc33182568703094c014800b1256206402c8253022602343ff86fd0922221c4fe40898016027c0248088849f002c04f8049009601fc0f2808989ca022441341e583ca12642518f5683cb3cd424e8f3a82b3056403e41918cd63e9a0acc00b264503168eb80898f220ada03ec07f022e022c1fd81e907e201f462e815d03ca127c25384a5018a3cd40c8800b0052011c02495791c8e3b247a3931d05f2198470b805502260b9cac4824f0112520c40087ff1de24ca441086a71da60e0411e88470ad60d840ac81951cdd093e0d881b52b05079662e807d0116057408b81e903da3cfc2518f6f09ca03b424c8f5b00620fec1f8800b008e0794ac68e531f124c7471182f900aa093c04494830ffe3bf441086a71da6)))) (q (q (ReplayFast.packedGroup 6 0x85c5d44edf9146153a601c5d70bb2174c6014edd845a0ada76cc82d0e293b5e2fe8c2e9d9331b410b8bb68907120c5ac82111765120e10e84829d5f19dc239447b8cee11ea6c3ceaf1d911d8e21c87631b6134362628d0c97b71024203840b17b5029e0378043014d221e06580c7176d0a863ce8327214d0a3644382a1051a0a0414c8d868543221c150828b1b0d0a36801828d2391221e4438ed704fa0a546c34ed7a41609fc80e4887a3b247341449006861b184444387b515de08445714303861a0c0a769c6470a813b36a928aff042e2ba26b3c5d70baa320a587c51f11750c762eb85d51acd0c0e6138c3b06062bfa184cb0f063a0c22587caf9161e2bfa184cc3b06123042238c0e108e13b266088c3b05fe309a186cec918420c3457b4ec986020c5c57c4ec593be270ca6989f49aef175c2ea85d31aed3b0630893b515ae087457f4eaf9d5e30341808c0a9d5f0c1c1898c209933225430e431d862e0c3418e8c989d5b020c29484a89d0f17f42bb49ff802a27fa587c301060e2c3a742c0a102793a0633a86dc9cff52dca7093cd09dd39ee96f88f29b7317946dc88749cef067413583889ce74f3440782029cdf1b3c2824e6b8cda19d43c94191a5e206426f6c5f304112f4620d8bd080070efc12f800309d52ca61e58b2884031c940b38fd881fb003400580fc82e7103c2ef820081c717dc0b980e290d30664434442b98e6084c5de4255872609546f69435241d0b0e161842a9ccf06dc8ac4e5b82c243ba44fc89f29c21ec272cc0c125d5395e20e8e138862384a102c41d1c1d038e071820490db21b4729c9071bad393e20587a891f71a8c47d4e4382c64b3a3d5c4110f5538fe1df86309af3003400e81868d53040c3544d21aa0654f40c34a8f951e35e43688d20951f1b345474de39bc64b22716c7d726110d06207815f068220fa6d8c32f07090d0e192834291ef10a447b4375885a36c43a4818f06e938a605282b6868b1c942ee816306891eee37287ba9c4f0f44a484db18c0a36c2711c41111e5387e6ef92e11031386e1cf886f107d385e115822d0571384e3ee92e69c1f17c49124df1831e37c2706c32d070d382628e85029c0b0efc1c24b5b8bea2d6a700c31b18612d6e36b87350f5d1afe21c8b5a88a317d422887b30daa1b5c35f4dfd8d32195a6fcc3e5070d37ce6f984ea9beb10c43eb875b23e537ce1fa86309bd7105c6f54869865a18c2215c42b0dd618144344df1885a1d241ba85cc9bdb1bac9254deb905a4afc964833d0fcd379e29a80009bc70cfc3f34ddf881e177c0b381fc9bbb1094221485980a24f5a1a0c82f10b20d026dcc9030ff620fa66fc5e5082e337c2404d8f884249c21a7c421069e112a489cdb91226363c393c4330e4d1cae0b08fc88e4f10841e394fa8c5f1cac31787269bb710cc44d4dd78852506a495c6f31255374e330823c9b9f002c0c14d8d884236343db4dcd86b201341ab4dc5802a002c0744dc18042004c0724dbd88421d042f887b69b6b17bc27985c50ad1329620f8ca49b4b36d402183549227324c6dc881f122532960ba8da529e9244e6dc83c71b72363c489843b08323292489c9130fe631946188c95191210b420a86cf0bba530a17ec07705f936e6190831b1a11091e0bd824706b523de47b87be9b6b0d546ce824c9b631d243e0472f864e1cec397826c9b5b1e84a0c4da98c8a1b6a494c5f508421ce4494434f869e1eb258cc7390f9e1eb2580c5f7083e2c62558c74116012ab65568ab1004d36966ce94c106a9368621c94c49b3b0d5433e83589b2f01e40d54d9382a6540a6c7cc31060631126c6c3570cf22baa6c5c2b9058201b498a4cdf906a337a489c9131925361e8079001052e40420d7c1e30b3206ba1a7c34f2a0521be43784429aff177c6bf4d858bbe10246bfc16103f93496034806d05e5345e0ce94ba9a2b192432786f69a23004c01281828ea7105c964432b8a761d4c397832a9a1f1d240c78fe899d345fc1b5918c99c3125c8164cdf920a1eaa669c8f9196b241c2e64cb180d60692657c03f014932963eb844a868f0d1c2004c9f864e1d6c1c24bf780d606aa5e8c43508950be617c82f30d422f2e036942684ef0b0415c806d04ed2f160369316972b063496649858be626125b4c4250732110a5adc7690f992cde30288b096571bd49a441ad8f9e1d6c0d687b296531cec121835a8de3181c3784b2784be0e12489cc3111ce2ef247bc8f71225290e1188a428b7f16d42df4b2388fe466a58dd2bf0f512c660bd952a962301dc139416f82de05ec0134b01883e4ef2578c63b28910cae195871e95d70d5c1ac804d049928d65198a350cad2a3e3678d1488db1d642364a438652009a090c12106b9280617a8a0105f128a696b9165080128562128c64940301cca13447b809611ea4ffc01d035527f62fb91af09ca08224c5c533235d26160bf820a92571bd432b49098a22532247bc7fd08851fce20f87f291e71b34a7548e790ea1794970952884db195c46d826d0709236e3aa875f0cad235620f92b481a30a4406843678f320d9a469c2852905055e02c81569063104c41848cb85264e3a41dc66b10751ade39e86b6916310bc37846698cba4c920acc66902b11416208850491371074a7e473f8a1a1cfa444c2112a7d221e10f953a90e700b468b41e583ca) (q (ReplayFast.packedGroup 6 0x4d9c17a8fb305ca291a8fbd1f722c94d463c58f54a68f4d1c0a88db70f16372a6fec7a10f3e117c6fe4d31838a3a7a526ca4d1e2a4cac9a386b11e4129360a882bf02a2369c9a88f1909323bbc1fe83f30f3a08ac3398a4d0d2a0bd479382e50dd234c2526ceef0f420ff43cf83f30f3a195c9b382f51e4e0b943748a4ca6cf1e7468a53518f421e7c115845f268e3c843398dfca68f054435582bea3cb1294357448d8016013472a848d27b13c0e77d8ef304e23c0a0f9c7a10f3a07ca351c6a323c94cc625294a6a3cb161c3b550c7893e129479c4e6d8cbe431a424c3730aea21223aecf550932372a316c36b06e639b21d5c3691d11054615282af18ba0eac9a381510716479499583f907e60e0c3ae862ca3cb4d9c24b93308c5b1e7c3ce91e50ed505469a383ab18ba0abc152827907d60fcc3cd879d02a218b49b693511eda18a49b1c4470fc54d4624b885d1d3d3c767b484971ea121261728d2a82a301bc9a383ab18ba0abc152804304f20fac1f985b902a2111c9bf88490942217433f937b26a24ad478e80a50b3a4dd278ec06f0142120c990859126c5212673c8efb10923c7242ece711de63c54424c84906d206ec220885ca6ff1c44753415180de0eac15780430ae20544052937f0e123ac29bfc3f300de0fac22385b928b24ad49ba859726194dd6766842b16110546037845f07f20fcc15793470566010c1fe85cb07d616e43cd879d0b8e08ac05081310266111c10480bf004e054498685930b2a06141a987e30f254dbe241936396c631cc1078bbca68f21849a3535d8e123de29a3c2a5055e31741d5935d268e18b6a4f85630c594d1e03583eb07e60fe40eb858b070a111c9899363092e3c6477b8f691c9a4d1c751536387d60fcc22383f9070a3d447798f151c923a7c9a3c36b268d4d761f983f926c64d729b6d36d0936128479c536d9eb2125c79e462d80860fac1fc867f27ea18b29b1d36326cf1ddc7b65363892e479499593318eee3d528f2c69d0eee12c63848fb68757317415782a5056609e47908eff09624d9c1d5836b26611d7e77f83fd07e60bd47c582e526c50eae77f8f5d16e2212c035806708ae089c790804307e60fe41d583850ebe1d849958f41092a3dc40eb90f5026204cc7128def034e02bc01b91e487573bfc7ae8b71109e4ccc755844107560e9c0d881c1066639540fa81470b26061a9b3c2b3054a3bfc2588f5d055e3c8413c8e7d117e0da442793331e423aac22081bb075512c615982a51dfe0abc258936705ca0b8c7c58b151c494d9e77f8f211cfa0da41fc83f307060ff49b38b1505ea4d8a9b3ceff1e4239f41b483f907e60e0c1fe82f326c73c841f583f3088e3aac2208d26a6bb0e140eb81a8a6931a7c3805347888207045c753319f261ddc7cb532f8d3a1c02995c7a10f3e08ac22e867f0cad4c9616e8700a63b1c247a4531b8e123e6a98bc70d1e054c3e3c08f54a5fb1c447bc52f19eba3d0424c8db6a5db197c32e8f4ca5cf1a4c13d88390dfe0222853c41d214d4b2616b9370a58b23442e752bd8c4a52721e2c183078a0622958c523255b1b3414d52a38cbe125c9e352718836080a502c041140948962d48ddca4371bac1b3520f882a1b3c14d51fd884217aca6351f982c208443a992f909fd47ce035804128a547be1fb83f10705213641c8465102a21328f6c54d1a79476603480a4a39f00ac1429466978700bc5e151cd80b20a1404651658d264e8a8abc82d2027230c95c50098bde13ca6f6c41b1bd909f68ab9009203e09f48095157a2ae0a5414491cea2af476c13f920ca26f4924903827d244d373e00b8dcea1571b4465447b1883a1ec2854c7db0f59429e3ef87b29be30c946f85061883a1f7c22650538fba53e2797c7391e5d40b62d4861c840b1f74102500f88761f1a803c2350001400634c93da8d8b1b543624fe990321c94a5f4fb5881e07f27d8c42f09e9327e1da8c9e85a70a641694869877a21a2378c42f0de11ade20f86b682b300e40ac4889881e22227d6c02f00010b3e03382ce88f3019c23c4fa9807a523a07ac05d01e93e9e0c6935c9f471ac48f7429b8bae0a6a7cec42d1a4d3e66149827b24353e464c0821112993e365e08f8984222d9a587ca7915162c3c5124f85969e08445d44f258c023c9430c4f7f96ae08445d84f7b86ae51dc1aa4f77882a1e9a7b9c41303fd3dbe1f183869ecf2ec42e68bc09ecb316c2e68c769637102c58d4f618b324c427afc015001603b20cdc16d03353d6e4eb821713013d5e30085fd19213d3e3008b0c9e974b84a694f4780ee4f0a7a1c07926213cfe00a800b01c93cee353865688f713a423d4f358c764c42797c4210f6d3c96a1488c081d3007400780e89e47052c0c14f1f8bf21eda78dc42906cd3c5e20c93a8930b107c4c241cb8106072a789c40903fd3c3e2eb85d31585066e29e819a9a07340c2338d069e1719bc33983569487290c23a4f098ce25142782c5d70ba635b2780c40718652fee2ec85d50ba62fea5a5c61116962b5c1088ae88e67108439987b689eb180427a4efd95ea086c5a74a43883e05ec025820282df107c521835906ae08ac0b74ef9845608b415e4ef59dea2bda76ec22b1db93bd6574871516053bc60648baa9ddb309c38a8bb28653037c013419b8652066a774c5d70bb217545ff4ee59822) (ReplayFast.packedGroup 6 0xe342c78c39188614041b7837485cf16e41f5820907e60ff417980911c3a3bdc73a8de91d460b8c5d68b53181a07c40dd82871c9a3c649c88f5c84cf0fcc1fc838d04ce3a0c2808e0684cf0b9c7088e1504ce38ba173c3091dde3c34783857506da0b9c69543098a023c9c7d98267850615d47d3424b9cfa3bfc1f983f904963c820e8c3f307fa048c034806d05e6025404892db0611066e7ae8f41092a3dc2091c091008602a40f0947307d60fe46d281d0814f099c1f08091008601bc05480a708be0ff42e5822b02461fbc09880bf004e07440cd930c83a30244124412383a2099c1f0834d0122010c03780a907e60fe41ff93eb03c2048c78a8e9f1de60a2c42e43ff83a20d34995869f0e224d721a6c091069a52dc7a0426783a20d34133825d1e81099e0e884a7091a1ab422f80910f42172c1ff85c10b7208ac266867f10b24caca4f826711f60ccc34f85430b021c247d985611f5e1c4c39488e50dfa4fcc4308e828b033c0c3818f06899b07cc98e448d83a2123498792ec891b024442c949f0e7a196a1f0c1d106f336ac12ec091296d07460e884a50456097413383791b461e7c3d0845f0cae1a7c2e085b90b960ffc47d8dc701220fcc1fc88611b320e341b983539b7e368c1fe83f305ea0a1c1a9437981220f8212ec1d1094a19f433c863b0cbe11541f983f9168a503c029807900f601bc6cc8da31b76370c6c8868903e636fc35c82ed04ba371c3be838302a10976113871306e618e4429825c83a30d340e88db700de503c048834d03a236dc03780430152117c3d085cb0f3e0ffc2e083f30b720fe4115826711f6195c7c9869f27d6078473e83871e420db43af434d845619cc6fe41d181220ff41f981d10efa3e4c4308e7d069a515c77f837303e63e2c17a828506a70b94656434d8efa0fcc1fc93f9071907464308f2101220fcc1fc8e7d037a048c77f838305120da40a88f930d221234144879b012233245b688e10b3e0ccc66294150e4a3e3a0a8c79f0f3a1a8a091d457124e1dea048c1d127f2317404881d1054e05446d78f5d094a048c79c43498e1a3dd2133c7a10f3e117c79d41278f3a1bda048c151012207441538db70f421e743848ed11b7d048e0e882a307d60fe4091409188fa074415182a702a20fac1fc809118ba4bc4091d49f0ac2158c1ac83788123074413c87a10f3e1a1c24f834d08ba19fc9cd80910f421e6c2c287110e123de40918f9a81230d4c0e8834d26561a94134826704c61e843cf867f08ba4e6c13c849f0d0e235c9bb95550ad623749f68127093e23749f6812b09ee02440e28eb0824f016c354802b005a0d240c68127012206c40d584cd028e52547284127820e044c09385811bb252540e98e50869319746fd83491ba9197632e8349292a3e02354c08f011a06c40e181bd020e047c08984cd0b021976a4a8e788b0327fc0d580ff028e380a266cdd1266a37521a9c1d1069a1e843cf867f08ba4e6c15187091e4d0d3624f805b03a20a8c13c834d06a63c54795865d04824a8c01888d911ba4bfc9f68807011a12ec083811f022637849db8e1486a70d3424f868704f21e54266803106a6362473681c30b010d4e32f803104f219741a988f50062127c3438795038636042c0d2a311b2235c97f93771bca201caaa85db0a6e154c25786030b01197633e879f0f361d0c2a192a325de3792266c34d1e9a19f40e8879f0f3a1c347a287091e923454a50434d893e1a1c0e882a304f20d3476a88dd27da133404881271d3d13366988f14869b09e40e882a3069a127c343805b0062379440385452926235c46e937727da5554998808d0abe13340938e98899b071408f8d83095e180c2ed879510ce223438684cc869b197424f948883a305446cb81d11b460d345978ef2869b07446cb87111df609c498b41d183a20544358878f1b9507466cb86b103a2212c97f8783069a365c3c192ed1b2e074437e88d704f2528c35447839b2e074442893ed0dfa235c354849f00b2473c3868d970d6209e49e3865d1bee0de21a6c79f0f360d3433e87430a861e0c7aa8de58cbe1294a1046a98d621aa41e583788e03129479e46a98d621e240e886fd11ae365c34492ed04f2479479c87012639074602c8d970d6209e40e884a5093e0f2c24883791e721c047a4465b8cb619747cf82711ef907466cb86b104f21aa40e887831eaa00c494f41d19b2e1aa497e934700b209e43588d970d5223749f691cf11ae4ddc24887c30d124e641b082ab05ba3d2470c8de5016a3d449f98e7100e24cbc79c9165269a15ac08381d1011a00b4724532f8f421e749a44f519e921e843ce932f1ea14d1e6cb86a925fa23749f682ab00620c448e652fda5da09e40cb529f8cbe1e7c3cd834d0cfa1d0c2a193fb25de065a354c0591b2e09e424886a9253e4bf26fbc67f0f421e6c1a68f9f1bee13a4370529f9b2e0aac16e93c08d5309e402c8491265601446cb86b105621c34354869d253e3e6a354c70d00b2124499593470d3e1aa29a3c2711f351aa699582ab05ba1e7435447018f420ff41f9879d0d3e2c5417987009b2f1ac4158878f1f2d1ac60a886b1057d29360a3858903a6365a358c6b1045619cc6fe9347149a1e843cf932b0cae4d449b3c78b1ed94d461f983f926a212643bc838526ce29b41b5878b1e214d9e78683fd07e6))) (q (ReplayFast.packedGroup 6 0x27fe23084631f763ef42e7497593022f444fc493f91864afc40c42cd84be0b32493c439193d24569a5861491f726647ad815491eb08644eb48e583d217b4351487da6363e1a43dc5012191217636686cf1459215600d801310934ee4054472985661ad2191c2d5064612ca37fc6652591022616b80888d733e444f743a7a8964ce41d3432390aa0c8a352c6ff2ad1194ea1f85508bdf063c4f444658a9a0cfc52e44539586119c55a43ff9636230a19bc5e92a6d089622f822482ab117c4ed8155044b08941ff83371d4212540c843ff88be3a8c24b88e11d550cde31388490321089622e8e9f23323a74313415593b61924320845f0026117442e88e1066e463c8c89193093e3fc423285ef0c3a230c41692bf0ea61f9c4e4803302aa06c40f081d7230244a42359173044a09345e5916106c20ffc1b8422588ba0cdc22f918f13b6217447091930bde1874461882d0ea6127c7f8919108ca4afc4e487e70e4205540f0918103ae44a42359173067a054c152835b05b2286a0aac03308ba117c8c784530036004c05280a90262425c16c8061015e21ec11287f102aa254a112c227044a1ca22f7c465066e117422f918f13b621744709193093e3fc48c884530036004c48a86530d7204c484b8061015e1a94054897510f617bc86f80332aa117be4ed845d066e117c8c788e12326127c7f886530d721a9423280c103de34442b285ee90f7214442287c32ad21ca68b982a522c11a9622e81e10142460414e8a0e8ca70cdc22e845f231e276c4709193093e3fc40f783331c3e2b04352865321bd1a96012801303ba0602329c15f0b3e25d2232c33708ba117c8c789db10ba23848c9849f1fe2464400d80130902417441688350266230c4829459014a18743f390df03c21ae419e9180866f276c42e88e100360cdc24c8497234e3fdc394918708ca0304099848128b220b441a90e51186241430e87e7067a1ae2232c9db066e125c42e88e1234e12647fb8729230e1e8c00d801320c600dc472846528b243d405290e5225e06c40a1865311861874700893e8ca71a946f5887d11e911964ed88e1066e125c83187a30c9e190423282d90db646c2232c9db066e125c42e88e109323fdc8d38131213a1e8c83188e5006e193c32486410ca6119440a887b11ea230c30e8a3491eb4afc35287e70cce11ba472c64f0c8212ec26286d923611ca600d801303c20294054813302620abc1549063213a459c8bc871385aa4b9a19bc9db08be21748cd88e1233a46942528ff308be006c00987770f1e1e048d1918323420cdc05494730b3e43842a6829d14110cde38986850cbe07bc22f82790e52458c1529175066e117c00d801328b243d4870846b22550cde22f8107026604c482f833721311ca622f8025002600f419d944b108623a4a3c8729215a4382470c45f11c21e2c8d248e191c2192432084990f163ffc3bc87850f22471c8e286b5231a09e415982ad22e245fc674803d16e21bfca2548e188ba1e2c8cc485d93b621243c5885988be117442c918f0936464a42cc49509424672424c45f08ba466424a91a48ff7129467045ef8c9e192432080250036004c32980210bde2ab442489030ff61c5451a48498c9e1924320865329a628d22f7c46108ba118c2f7856909e6054c36386a90ea51fbe7a587148f6b1794a2d89c8832306447528ea7235e189e313862325a11e5641788a50aa11e0e20c844c8ebf10a422146b9927e244c53346b18a36247a354d2e113911a9641692bf0ea615343f344c1906a1302351c79d0c164b420c8c6291d7a18a431086251d7e4b4201dc03b0cd60a3c0c8846e8d2f18eca1c469182c6057c5e6467d997a2f1c0b08b6a8cbb01b4a38465b80aa0454253808c8b03015c2c046398dfa4ddc9a993988b0b0ccc1d34581805e06f414a808e8ac3105436785d70f5113ee1078b4e899b13e4850448da5f218521ffc293051e461a1f0c28f24790de601e93fa86eb17ac853436f8e063eaa1a9cdc706d60d4a1a6c1e101510c2617282aa85cf0a1408f80592861049e3d08695024d0a26099820883eb0d842b581f483a34bec30b41238e1a3eaa087c6290fc60fac1f98446814f0a24a11409198ba0744053809110b2527ca37810e814f0744053936703a2048c3c5875c821f0fac1fc873d021d07460e88123014e0244a5b92f084cf431c6d784971b55097676093b51611092e3da830d15ce2ccc1078af284934e146d9849f1eb1074609181d1093e125c1bc41d1814e048c6d784a504ba3ce2091c09100860924053812303a20fcc1fe806900da0bcc3ce810304963d6470e84fb1ec5092e1f983fd05e61e74081824b1c4213dc715424b8f3a040c28084f91ef10746091806900d601b4053809103a202ac09982e70496125ca5b83f307fa0bcc7798e1905c60a1c606424b814e048c034806d00d6074404880ab02660b9c1f983fd05e6006c3d0879f0b82171c115824b1cfa19cc32b86970d2a163c3c8826684970b9c3d0879f0456092c77f8e110ce6195c34a85011e0d092e17383f307fa0bcc3d0879f0b820fe42e3822b0496389433986570d2e1a541c6858f1c5e2124715424b85c60b9c1f983fd05e62d4c0488c0d0b720fac1048bad05060c246f7824b1d5607c41a58e5486131e741f985c118921e843cf83f90b8e08ac33986570d2e) (q (ReplayFast.packedGroup 6 0x10e6327864108721b721e2cd311a2232f468a84350c9e1904012801308ba00841e28d830db633842f4862501da217483f911b24ba36040f889a3134e36262338c5c99c3193c68a860b0f3a33826c1c64f0c924b0437d4d818c9e190436d879d0c1636042f4862510ba46a26c0c64f0c821b6c230845d25a213cc42e808a9a631f5c68a485d90ba28e43688ab49a233454051859b13dd33a6230845d2011338632492d10df60fa49024cbd9a2a23941664c0d8f5a1594a8141e583ca3e524c0c5a10c6718cc4c04bd1859a3452591cd15014606444f74a9b91725484a8f4a798c9e190421186dd0f6e1e049804a7587ae23ca4e8c26725e1273630089f890631b4441845ef981a275a27ec64f0c82118422e8dc109da13bc21cc5f50db50d0620d8446859b27bc051c3ff059a028c1a08737129a27444e689d7072a101491284fc859b0d041ff864f0c92009400d84390eb60b3417d87c7034e1bec28589d7063e26ea285c3bf2a250b362ff87cf07fe0d0439b89f50a32483c4e142a190b2117c22e91912336125c8d340a387fe193c3248641004a006c00980a307c6107c150875b076a142c99e81a70c1a122c2c987cd0f02060c1ad941d04990a861ff83410e6e028c210841f0542009400d81a514f217bc54d42a192f205544a340a387fe0d0439b80a30f9e29d43278641004a006c009802108721d6c1da850b267a0c9c0d385930f020d641ab94af049a0b3415045ef8f9e0ffc1a0873714e9028e1ff80a3076a253400d83ff004a069453c85ef00360ffc01281a506821cdc89a40a386820ffc012801b014610e40d28a79129a1cdc00d8025034a2a6e2f7913494f3117c231860d0eb2163a39bc94d043a275a2f7c5ef13a1028e1ff802500360bec0d3850b0682028c53c8b1909061cda53cc0250036069c327864114ea3e444fa847113be1b64366924922b211040dd895c94eb14642ff89f50bae186c46687fd129a274450489d6868310d43eb87830fae02b421a87d707fe009400d82fb034e23ec9858013030229d4324838f07a2509c4dd894d130227442f785d9139a057c192834104f6433253ad30b1f2125d6460861c91f710d43ad83bb070e0f9471640a3923e028c19089d68e6f0ffc4a6898102aa32f44fa87371a22396c4f240a3923e14ac1ff894d086a1f5c17d89e90bfa028c4c085d914361e0c4e640a387fe009400d87d7086a0bec0d3891f129a004c20d8e2d13a217bc47d83d1014626ec0408fea91f71f5c5e84453929a086c48f43ff91f60ffc4ba859f0b32184422987cf14c314644d5c52f235d119622e8465233123ee1ff89750b32298455e815511f626ac4d1840b14e929864ba864f0c821e8c36c83ff0b3e16645668a61081627a44ef8a758bfa4ac2530c45d14ea29fc53c84670d9a46521ffc9750b3e166462e8a61159a277c54d83ff13e92a6e32786410f9e2a6a1ffc5270baa1b344f489e513ae17f41ff935a959b10d45914a618c222b324bac9750c222a945308acd95222af63eb938c94c325d4552851914c12a9607092eb154929862cf8cc90b3217fc30b88c3105a338455e89ab1bbe29840aa8929159933862cf8cc90bfe185c461882d118222a42ff859f08be27944ed898108fe14dc65e8ddf0af23a1c4e6818d079a142c4e8836d247533262ec85d3134d32f63e7815513e922e622f845d1172548c24b8c9f893e408a591c7d729cd25d62cc89e91646184429a87b908be275c48f86b113b61f5c1e9847f12ea08548cd4b238c2214d42cc845f181a27a43588b2313b522e622f845d249a1fec93b4737804a004c22e84630be21cdc45c4aa19126231a229c45f08ba2b34550847f08a6463a606c21f123d2cce44c86148b5316a42214a599db2230a50dc21116650f8614983e0931f296450d8715131d2f362eb85d515692cce30b92f9111127f6a6a842313f92c6e39c87dd0f592bce36e8f2e917322e40c0856895cf1c948754ac38e4a45b2516c60f14592b0628794c8955b1b748294aa58c9e1904230845d0bee038436d84f295371b74a6a4a6d8846082a507c419141d299e2fb94fe94ab10841ac450b864e10e42854a35a3a20a148054a2d8f3607a42fc92d0941f0c9c1d783589413102c5b44963911e1cfa35cc5ff0ccf143445d446588be4694470849723690d7697c861c851310bc79241df83be4b441ae82891d790de65618155134d0a260f486b90b3611747a981e9004a004c0c182891cbd0d7622e81df25a23d4c22f8f6b06ba0774ad28dc886bb11747a984631cbe15a4144c54d13c9077e22f845d07f20fac0488f6d0512077c1ae81dd0eba31721aec0911dd611747aa84631cc215a423241df86ba077c1ab428988ba3d5404883eb07f2009400982890a8615345078e61030e0d5c0488eeb08be3db422e8f550c92006c1da879107963e5ca138a2d10750a2622e8f550cce0244775845f1eda1e74012801b0026118c50485690b2628d40c0828906f2258c5528a9b14aa4bfc19d88d91e6237c43c88a6d1f2e0efc9e382990152372a144c45f1eda11747aa83eb0036004c24a875d1f060a240524a3581223bac1f583f906660d5c3c883cb28e23e5c6e58299107528260488eeb07d60fe4324801b141e29741ab83b50f220f2c7cb8a09284e28b61408f10941f0244775802500260ccc19f81871cc1) (ReplayFast.packedGroup 6 0x30c2194c01301b20ca206ec01301ba2fe2230c461224e3fbc0da90dc88c3433c7e681b31fbd10e60098a05004e035c0c043ff8d2219f21d9c00f27c106465d58217184d006e5d5821116a1004e0c889ef00260ffc00d40a38766504a00dc4611182028c0c889ef139a006c0098439133e167c54b85d30c362f4455286b088731184460882b0f6206444f789cd0036176420481ff0c360304284843917a111863d88e5313f1028e0518191148d028e3d8819113de27e422f801b8322006c4f485990025006e4f7846100362a942fe80a3197a118400d8aa517a1028e4f780a30ad628b4230401b803617ba230c01b03222a4222ed4cb2a05114e452889083231684009c45313de004c0c8851d08c1004e009891f0036117447a895c88bb08644a6445388ba004c229445d8f62117405189f888bb1174230c013123d117e729897488bb10a4300852b0c9218721d7d07111850896202839f0885004e00d89db044a27bc05180130fc61cdc23241558a4e009648a88b08027004c0aa802525d634842fc80e1075d055611289ef0146276c2c984fd0c9e19040098155181a119422e80e10db633a222ec45d043a117a0aac0130be608944f780a302a9117e00d8b0e88bb25a428f88b882ab006c3f192eb01c229e2009c013044a27bc05189db00363e444cc89b508ca10a43c588590c3a52f44604013844a27bc05189db0036117423181ef0bb23e44009859309fa119430c8781118620b40aa92b302a615a42f887e282ab055400d845d08c62a2c2f8856902a607f42098a24802708944f781ef1f22276c00d845f004a004c22e818308c2257453f816121be438424b88e121c9118611289db13de07bc7c880a308ca1e2c42c861d1182230c483882d2566375c4be8161159108964ed859b0036193c320802500261174112863303d217b447180e108c21b844fa89e513be270c23386d31e8a189c9394225844a276a42ac60b0f891ec600d89d68c9352044604461804a0ebc69043d78dd23c921d7c64f0c822bca1bcc7dd27190a9e218846083cb0ebc99e41df8c0222c2010c15303f9006e0ef801b03ca27bc7c88020854344940df905080430a8428481e513de008415382050bb2193c32086db02aa28e459187151ee62ad40608ce8854f077c0f289ef054e028c4da42a783ca27bc0ef802113120a842848601241e08144d9402183ca27bc05181e513de077c66482a10a1200842ff82a707ae0de44d385f50fba286c6c78a5c854f07944f781df19920a84284801b0c2e230c416894715360a9c2fa87dd1b1e255a1ebc1e513de077c66482a10a1217fc30b88c3105a230448383d7131226d490794ed1366395c4c943d79afe0f5c209941b14790b362098d7e804307944f785ff03be193c32086dd1992006c15085090c2e230c41688550042254c30b88c3257e2a6c42e87b113450086009802101da193c32086dd059a09444c782a713121ba432449538fba12fa230c3af288d0a9e4448ddf12d9077e327864103be17e41538aac83bf077c153d2f508c1077e0f289ef03be3c3c15085090bfe26020efc1df054d22e64b48953117625e20efc5f325ea07a40ef92d1040a22e44dd4a9b92a6483c4bc49bb83ca27bc2fd82a10a12270c90789f49173006c0f2845313dd1f1e839828f052609ec9054649a0ce45ac16d91b689fb18042fe8ace8037006c230c2a103ca14d200dc46121120f3c05086410026006ca7982510f160b0200dc46121121e2c23083cf01421924320801b00260b0415f825129564c52277c4350f8d13b69c3856088c326ec18a89c2854f0a840f2852e8543276c324864105420a9c27686b4854f2a6c45c42a1854e006c15084fd28b242ca150c2a703ca27bc97a8461014213b47c882a089db1e2c9dc4461854e10e409686490c821ad454d8ab68873118422e84ed087213ba55bc2cd08be26ec356929524ee140485e4a9b83ca291e28989ee8f631ea44e4841513110b963fa87a8854f07944f78bd10c92190454d86b507a211743d88bd524ba117c93c8a9b054e0ab4158d5a5206d0a9e3d88bd5247e117492e82a7000219ac13c82cd253a117c93c921d00ce0ac4248884b26520e9483f93e70a0242fa158c2b7054f0b343d88bd5253a117c93c845d24ba2a6c320801304a20ac415393930832487481b82e509324ea45234a9b8c9e190436e8a9b0f631ec43868ab68f631b1c42e87dd0f612ade166870725292a6e166887da53a1c2494947b18f0a1ec242ac9b5156e1c5451e41df8b8216e442a878b0f0a077a42ac79b0c9e190436d8855059a1c343838f8a90ab0b3443e41e58fc207942d088550c4a2a6a0f2c5a110aa079454dcd81153631726c0c79101590796310885503be1e1462e845f08ba27440f292d09a631e241ba4a9b88ba2a6a68ac59b030d27fe2ee853702c63fa20efc1df13fd3446148827b05264042670d1c9050a400a5e8c50d13bd2f368ff828723a52c8e41688c3256d0d9e216836695a708441ae888893472f3455a8ad3136628e430082112a5a1c521e2d02b134640ca19bc7d3260d0b361668d1517a21424a8283c50a120cdc4ef88e58a423172351c7d50c550f1632786410d8e1b642f480290d450b3668a83c5164623941664cbd93ea175c4c0c61511864afc76248e591ca26024d1c497208d0f1668a83c50599)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8a404883f907d60d5479083f31d56111c2208c4c84530bb41148091052a0ae40ee8f211d5611041f983eb088e010403680911db609dc169807b1bde0b5461342d39e423aac22083f307d6111c79083f307f231740cd877b0b0e16247c983871cfa0db462d42779e423aac22083f307d6111c0488edb07f251dc1ab8ceb05a60b5c13b42ed81223b6c7908229052a385c15c806d067239541f583f3088e0774755844101223b6c19c8e5500820ccc05282d3025a01ec21c81471cfa06ec5ac42d39d5611040488edb07d616e46f7820905aa1b8c5bd81bb1cf90a560488edb1e420a3c1f583f307f23aac22384410f020d5c7c7833b197108a60488edb1e420a3c1f583f91b6e0b04017878106ae3e3c19d944b197620f437e8229052a4fe44e8429581223b6c64d82d705aa0b4a114cdb701223b6c790828f0f421e7477f8059275612447c98f8b052a1a747ae932504510a5677f80911db600bc7908295092639f40de83690eda0dc47c742db809e17c2169cdef04ef05747c3426f80b22f0a134c01b1861093e0488293050e3b0a0f9c1f3094e12846d541f38e0236ca0cdd36d033505a6149827b1dfd048e3888348814f1e3c02940798dda1ba469b405380a601e47cb405380a61df40538f6d0246372c09cc49f18b9048e7df816900a607840f9812305520dec9544123814e3db4788806b00a607840b480911dd61e8409187091f6e04e47aa87111f0601ec6ff82db124a12cc25d883d0d2e042a09cc06b03c20244775866127ea3ef4334847911b2051c99481391cc1048e0538f6d092e126c7aa8f83047e048a0f9cfbf014e3db40488eeb0b820fcc1fc85c71d16163c2ba81f31e220e344648373092e126c7aa8f83047e3eac16b8cfc83e7029c7b68053055201b466b80a9092e01147aa416981220a4c77540a780a611942b280a703e63edc0b487a10f361c0c8498faa82d3137c1b7413981223bac0ac87891f79029e62e8f5500f23e5c2528dcb0dde12c203dc133195d01e63c880539e62093c6e5807900f63e5c029827701223bac3308295005e127c9e388d9265204e2029c0911dd601ec7cb866100f2014c798824f1b960a547df8685014e4fe47b6849f05a64f1c0d881bd0386235c7458e6126ee051c3f49554814f01ec7df87931f2e3cc40488eeb049e372c14a8f11057a029c27e884b094a4ca47aa888328ee398203dc5cb002601e40298f3101223bac1278dcb052a00bc3d083f90b8e1e147de944b107a1bf40538f11045a1a6c7d1942680f301e403d8f6d0ef61a9c1f983f9108e1d3a03dc01300f208b41278f3101223bac3d0879f07d60fe403d8f970d36195c33786710cda3c2c7de875d1f560cec16b8cec827318cc11e407b81223bac1278dcb1e620b4c0e28ebe80f30d8479880911dd6093c6e58295005e0fcc1fc8f11070a0e0c249816880a73cc40488eeb049e372c14a802f07e60fe40298361027201ec788838300f205a67b68b7110964ca4a258fbd0ede18cc6e98f9680f7014c79880911dd6093c6e582950f421e7c132807b04de3db40b482691f2e127c60942699e620244775824f1b960a541f583f90cde19c47858fbd0eba0cec65d413987e60fe41c28077070d014e79880911dd6093c6e582950f421e7c2e085c700a601ec03b8f6d1d1606f409c8fbf0b1e0db42ba8cc71aba09a43ae849f02d219c47cb413980f63db46e580911dd61de41698f9680a7014c7df813904ef05447b641399e221a4c0298fbf1e620244775824f1b960a54017879f0f3a1dc47de944b107a1bf411484e71d1601c42c58e310ed60bb434e8fb680a73c440298f3101223bac1278dcb052a00bc3d0879d2756212c994944b1f7a04e403880791c623db413b850109fa3edcac082bc82733cc40488eeb049e372c14a802f1e22014c9d5884b2652512c7de885127da0dac745858104ee04e47b642778cf61d7209ccf1107fa0fcc03a8e3103e604e47db424f9e62024477583fd0b820fcc1fc85c7051e093c034806d00de01ac71882f31e223db4745838305c60da413b8fbf0b1e15d4695424f81223bac798828f07d60fcc2dc83f90b8e112432086270ef21e141c2838706ae093c15681d727d651cc5b5803f1cc215a410583fe8c830244775833b0f0a3ef2313c44901223bac798828f07d616e41fc85c70f0a3ef41ab862728e651ec7308f550ad25172313c0130ef23efc3d083f90b8e0ab47d18b211e2111267988f9708920e2c3138f6c8c670244775833b0ee23ef2313c6270acb1c447c144499f2e02447758f31051e0fac1f9844907f23efc3c993f51eaa18cc32083870aca20ec7b686a7108d15960eb80911dd60ccc19c8e61008215949df4641a7ea3d540488eeb051e1e7c3cd86491cc201040ee85650c820ccc3a181870cea051c7d58e8b05ae0db467c839f16f1190604886411dd519260488eeb051e0ce4320c83b27f23db2319cfbf01223bac798828f07d60fcc1fc8f1105720e141b594731cc20d5419c8cb68c4f0244775828f0c4e4ca446c92a30e1a3d5411f8faa8c4f02447759569110637fc730813328b109de0488cad0ef209da2f8c563030d17be020806b039e02922e5c7791f7d13f61f983f90e8a0e149b944658f223e5a16dcf551f56024477585cb0b7237fc27982db1a19118e28d92b683f705840fd41918322) (ReplayFast.packedGroup 6 0x61c00c822b014a3484397808512be0fcc49a899b041a437c82a8fc921b603240638081022d02162d080230b363484397801100320294399864b0b2a4c443219451030e08ac042872b12aa245c4a281670e9e1db424c90df023a415a3b6d0e1023a4162395c22b0e56058c3a78083123624843ae90e1038a083c88083d112611d7624f849921be442c0e2879121fd1d3e7e88fcf1f96125c7ea87910f0a3f3419d8fd88e5724b44c680830e5502162d080230b3634840088019014a1ccc32585952622190ca288187010a021c334892d131a1cae106872a8cd3021c0b183a11fa23f3c7e684970f223f52042c5a10046166c690872f002200640528733030e255448b8945010a059c3348fc08e6f1cdc3a791110946441a3a7c499093a442239bcfd11f9e12547e947338b362782397c011003e0392380c5db095e518a370c91128351b1616a869c8d63103c1078e1a8d470044011823104560d5c1aa873d03051a7650b895102be261a34dc6db0cf904260848ffe8d0b1b3c4bb467d85b20b548b4467b846a2b0a334c945018e254232bc50f27bd193e12f933c8c930ae43e389fa8c831d8400146338f2e1774431462d899216c42a8462788fe141a165c2cb0d8917c630586a28b9710cc1e145c18bfa0e0a2dcc3d1068116ce00e80170025162e5fb800f21e9160630587d9086a1f222b2c6c726b113f623384c68963083c20285e51c351196a6a8e810f591146363905282a3182c2f587c902a21f2a21cc42909e90ce6305810284ef0ce413b40fb850a1242039c07301f50ff601884a300b23b821fcc2d901a50fce529815f1335077632283b5064e191c31d81dc87930d6ca5b8db482a31a7498086bb02a10eae3ad85b283b301540ec43a780ea4c821b2c7c3272a0d921c5c6bb0d3e048a1c1c5d30c310e0629b85fd0af10ca62f4852d0c55041620e8104833b06640ce8328869304bc9db416f8d7a02e425c4013802605ba172c0130e650a5e00984508503004c397426d802624aa133c0131451092600983c88453004ca5041f380260e020eec01304d9066e00988da8317004c7d141518026062a091c0130cad009e0098026821f18343ac87c4814f4de4a8893fa80a7014c05382290d56043c62e87770f02048c0a8819b1e5a3c74430838b00de3a24786836907f9066e3bb819a82a3014c0538229021e317414b812305ca054431481dd03e6369c2528f1483e7048c62e8229014e043c14b805302a218a417281dd04ce0a0412483f907e61d141c28c0f149a07ca0eec28107d60fcc2dc8383049207740558447026612c2124c74507f20fcc1c2809107d60d5c14085b9256a0d241248cbf042e2f1a1c1c09107f20fac1ab85b90b8e3cac78a84971e3201bca3985690692517472242e58d56024415c424981220fe41f58357050216e42e385690692092471e8e411cba392401e836b074d092604881c128023b0c7658ee306d647b2091c0a70452043c35580910572048c04883f907d6029c1ab80530452043c14083f30a8e0e0c12487771d123cb478682e50871048e04883f907d6029c1ab80530452043c62e829702a218a414086ab07e616e415e8777070a066c124838d256a0d245e38cbf042e2184091438d8ac6074c8ea4249981e07ce316838d1ddd066e1fc83f3070a1aac04882bd07d60d5c1408f2d1e1a0b940cd8cb710c20eaa0cdcdc7093e3da20a8c19b10c21e040cd83f307f20e0c0a886ab03e63bbc7868efb1cd2129c1b68da300de0ff20f9c19b07e60fe41c1815105021aac12481f300de0ff431683ab1e590ff604883f907d60d5c1f9838318960d2415c94728753166c0c2424981220fe41f5835707e60e0c0a88249075218b46258349009e158c43c8187030a005c2389459057a303a1d4c09107f20fac1ab8f2d1d120b941b481bb170d092612481e3282e18ec1a9c59927b50b960488f2d1dce0cec7dc424980de167c7b0863b26f5066e12486ab03364fd4022828101220ff41f583f30572111c17280a900d20bcc6c342e581220fe41f583570b7216840ee92b506923b9465f429780a61ddc14b8c5d014e08a408782810d5602441f583f307f20e1415c82e51d2a0d4c034947306aa38e47488e9907523aea1a9c249162a0d4c253935c86a7024435582b907f20fcc1c283531b4d0b960298629014e0fcc1f5879b0f3a4d8a14bc0a70452043c14086ab00a602441fe83f307f21ddc3c0838505720bcc74a8e9901220fe41f58357052e32b41718e0a852f02441b58ee71f7238bc19d82e31955095e2eb860105c9043e0878c5c82470244091849f1e323b3c12b8e4d038a5002091c0911b3e369c6ca829703825002087c10f00a608a49fc86ab08ca18a42cd819b26fa19dc091446587d6029c1f9844708c912c6104936e821f014c053822927f21e6c3ce810f0491124e29b84798bba3fa2232c0530f361e743f14449808a11d212bc0911e320a5c76741cf828e073c020825688730da465b4281812210e41408ec68873024414b828b1d850e461c88ddc85030a5c1408eee871b0db4734436f86de1b3c3668cee86df352c3688cf684530dbc11443718f421e6c33686d886df1e2c029434981220d247638ee3067a38f21a4d38306760cfc72242ed8cda1b6a169c06d055a51ca14ac69b055a2f2a13bc1b716a908a6053805305da)) (q (ReplayFast.packedGroup 6 0x149c81644458f221e2c8c643f38632285a1f5c0850a0a252410e89ea868b0c941a242ed881221bc6c2427f831a15e213ec405080e285a127c6010f7d08363e887ac810f0834043896a841b083439b8a5a846317e453641db83b60c8418c892283b724c418d8a20834b28844a88399143905a620a92b08237046c50983191481046e182830f144102160428433137e0c144e24085810a0fac226816907a202143c6811b136d05a604283eb088d046e116822b049e05a476d4085845e08c4042841d080216ec2288028810b046c13f89bf034a106420d844503b608b411583d1010a19a43c883f322b9076e13f81a5088a4e320d2c9bf04fe09f408d822f046210041e381e1045615340f481db0032008c1dd81a505da1a122a6c2d71d1d0bb616b8e3b036639920edc0110046076c0c0427f84fa046c22384030832106c13f8a37142e153405689870c96190c116823104561f843eb8775146628ec1c28a1d085a192433d821505da248a324c6010bca1cac48588c30f7e1c1430d454d845a08ac324427f82361b3c4f8427d823609f42a680ad083610641e886a9271a021413f866913f509fe116822b04fe1e1c68886908cd3008c00881810456260c501894f141a057c334869a8d531b649c6869d045a08ac354894f12aa0cfc39746d98e420044011822b271a02140c086d9142e19ec9e8472fa01a0a148e946d984560b5c87d46a985ae45c40df900c8d370b5c86d454d889a09f608d822d045e08c4115827d0802502422383d1136d09f62228419045a08c4115827d0f8e1dd41c289bf0d9e08b41158a6914e208d41c98ce084fb111476e8a110d9e27ea08dc02925ae153408d84451dba26dc3288643045a08ac36d827c82374e3408d427f84fe28d208dc419010a046c05683d10832106c1f94669930608444a7454d80524b5c08d841b083215342228669056a02149c683f38cf60fcc18a8a0c87e71a6c10883f313051a6e18a894e8cf71aa44c3466980524b5c20c841b0236153422286690cf61a6c4c38085271a1aa6519821112a11a6e1168011004608ac042938d03021a6c5068973135a08d40af90f1050e43da34dc6a904221a6c4c146a9929e1a6e11a8691845a08ac5e6467b888a106c20c898d010a4e34531821112a919a61e8854c8cab476c16a90768a9b08b411593411c2e1f1c4db42ed81421ad208dc11b05da1944321822d04f61b6c8bd42ed8456194432186db22d1046e20d841902360bb44fd8a111406260c008801901521944321822b07a61b6c8c491690cfa1532176c41b08320f44328822d002208bc115801f1c2e02b432a877f05da0394096918922d245ec8dc82f3213e0cec1718a3e8237106c20c822d0022008c1158669142e27ec4c382b702364eb433d89508cd308b4115866907a20ada33dc6510c86057c36d90e68cd3106c201898314221aa450885e50ca2190c115869b03fd046e116822b0235195632882ed045641948c480ad22d219f43bf8a17067646e22a6c33b19bd09fe148827b2029021e04389548403080410e8211132908064d6820f1509021e0b38944810b168428286430caa02142cd87430a9a00440118187010e25544b58201129e0f4476e420192ee1c94116822b0cd217a49a189450402059c87c827f21f919a64bb86510c8608b411586d912ca1b34911920304fe412a2a6c0110032413405440878022168428287e1003221242d0854d0b36004401181870b2a021c3c88733219e11840dd81ab83823f1a043c505010e0f4477c40878032192c2d085050c86166c0088023030e51442ca9311045a08ac33d81ab18ba26dc043828d0efa16043488669149e29ac6878a5e8d2329bc5628d0f157119ee04285050b361654116822b07760a345088a071406282c73789fa8a9b14142d08011004615342f68d152685153628287e12772168404286430caa08ac2cd87430a9a25544bb895112d619ec4a7454d804600440c086430caa1d0c348872f0c86004400c8087015251442a646918c8619543a18a11140e280c3488ae68e6f057c4d247338032008c0d34505810a1ccc28289f10b36165418c8a17145e27fc51845058e6602145288a8714421b3c2cd859514f6141454047338b4225222a6c22b1fe23f249e78ffb0a9a296a397c0110046061c32186550e86257c54e8a531526058c57343f38ca2190c36d822b131a0fcc4c38235240d1cae41692bf1bd6378c8af43f3935e1b3c4c3411781423b72063c22d002200641158e28810b192c00c80230caa16842cd85950a824c44399808518ba045c4b789550022008c0c385eb0f3634844a2816708fe392c06385152221045e2d0859b0b2a1ccc0428c5d0032192c98886430022514432a80230a82061c2f5879b022e01fc690820d0e6e1d7472580c6822f3174321801128a219540118541030e17ac3cd8d21022e08360b081631319045e00c864b262200440118117041a392c7e891070152031c88884a1034e444c86982b503764402063c651003e031a106c0190c964c4408b86510022007c1068e471f9e02a406380190046442424d81a72216434415a81bb21fd083600c864b262200440118467092a125c106852d0e6e44640d380a9056a43540dd9102841b11fc55441178ca2007c86f90e11c6e125487180c78c4252d2042c59b0c860044a2880230b42) (q (ReplayFast.packedGroup 6 0x43405783f880d319fc0288059236643b475b8ebb02260a7c03e81c3036a462c899806922fa1f0c42893ed0cb647348d6849f09ba468c2c1854a80d30dec15188df00ee509c8d186a100d101f614f836522fa0dfc9fc91a30e1a13e405984df235901a628091be80cf0d348c540598f16471a01cc6ef005f1c248df4007800e468c0178ffd006b01bc37791bf26461c248d9402f800e468c0178059232e019c8d98699108e511489990a10072044c01a906880cf01648cb800723461c34034870901660b7409291be80b3016400391a304f6019c8d9807d09221f0c8df8b152141022638891ac80fb00bc42593292ad21bfc834815d0165019e00391a300ce51148504067800e468c34c802f108e44cc0ab8791231500e61718007234609ec01c86ff016601a403391b280d3016413d84a505561bf419d406780fe001c8d1823304a61a64062403985c6016475b8ebb107a211437e93ed092209640ec91bf0d06128c8d684fb27b6527495e84e30a5d00d6171827b096602bc07a883c800f08cc047807d000e3ff4017849d093246b48cb948d0ce251bc83490ed023e1e447fe825323160adc0e1947f11a646fa003c07d011e1a4c033827b000e465c01e8495235a00d45c5918b0072212c994944b03e900e612c883909ce0b74850913300d20b1c87a4007811e1a4c033827b1d6a3ae402291eb0ce2514425d85430112041c01a91ad27ea51bc8e190ed0072056419f883d1082210c37e881511d2096441c939905c20b7c850812d00d241a416a80d501a607dc0fc8007028a06c405482b523160d8c42d862f120a1c3c3d44089811e19c402294510a8609ec87a8b8b27ea51bc899918b238643b401c8143036e051203ec08f0d26019c13d823301323ff408591ad006a01f48cb823f291a02cc834854d04762c7c41e86fd0622096203ec08f01323ff408591ad006a11f413d807d01110266047869300ce00bc06191ad013241a4068811f05ce199407d82dd016643cc8df40c3805e023c349806704f613dc09591bf04de1a5440087ff26521bf437f825901660b74a0f4099805e023c13d948d232e02643ff883d10ee076437f8827214202cc25d834881331a4c03386fd04b220e416e80992141023e03391b30cc2030c07f8ffd0e22034404791ac81ff46cc061870904f63ad475c810b235a03fcab4883d108a1c3437e937710fe02cc3e19165047e180c8cb8925046e130c25e86570a6e22ca061d1b30d2609ec1198253093e126c24b8ffd235a465c01a80ff008a030cab48069107a428437e883881ff46cc119825320d2023c24f84971ffa465c01a803f09c23714061408fa0d21984349806704f63ad475c82391ffa00bc19d86fd10360aac85082dd025e02d407f8071226618e4161808e867700bc33087ff107a023418d93708473198413d8b910dfa4fdc3e190a08217042c0e7c7112365042e13d84f9214201a40859069007e4fdc096883d10ee3ea48cb815d26c202cc15a86650dfe0b5c8c58039047243b419d94772385042e27b91bf0e2246cc34a827b0e1e02cc8e386bb0efe042c8e1883d0d1900d6349827b026604c483490a105aa00d441c884d25ce212c25d9197265247ac45e91b280fb073c876807d03eb1e148e141cf8d26019c0e7884b110a4e640fa91648113468c5c591330cd609ec1298eb51d72462c1c488bf06d2212c8fb8b2d25fe4ca42b78573046e209c04483a50a221c0207dc26f272a03ea1a4c349025e1b7ca9e80ea8b5343b40e788d88a0b002c99044fb8172135c46844e988463c7a26ec47728a21374269855b0b9d0eb602183ac88df2efc40c8bb8889f222497c842a888f2ea427d8c1087c30f8400044458c1a1d643e7843b0f9109f61da827c8857084427f4403886616e20fdc5df03f50ff625087fa87e70e546f840fb80b203ea1f5c00f0b650eae1078d8483cb10c40f242f385521972167c7d5075505be26d816e858709ec1674281881a0b0a13ec4370501034601a80d084971fcc521422daa4a10aa115c3bb1be90806289861c83b70cbc38f41a58f9e383a0c0c4350fae0bea0a8c5a90c31046e3e88150802302145108011063e27ea008c0850022288208bc03510064dc2076c011063227ea072c82d1186118a063c82d11861c62043c40f089d00ee30587ca80471504440401f8a56486a00cc3b10c9d004e2eb92b88023021400883d5022e076a008c085045a004400c822b003e004c01d80c701ca0f2c282824b00461e3405282ba8047008c0088181045645c487786c520d500ee0098279010a08b400880230456007c083811b0302141410081a522e245fc877869d010e00e416a82d70a8641ac8de80ed09ca13a425d91af233219ac1fe803b08de3ffc8c68877056a04b437e91b50f86428a0d2c01302361e2c70b83bf034908061008945042e25ca0d2c0850a0a09f49b78319034908be41688888237004c1e58e171dba194432186a308421b6c20183e3010a192c116822f02360bcc17a812d0dee249c1f5936f0faa182c3bc87c887d7021411583eb0faa069433e854d20c906960d2844714650fae042822b20d6463433e81a48027004400c801f07d60f2c70b878500250fae1f580850a0a27aa1f5c3eb04fa0fcc22289488a9b0b642a64445873e111470b83bf0632111a2a6c2d720b5111e50e8a271bba) (ReplayFast.packedGroup 6 0x92430281cd08ae11640a288a1260a09320a2c2490c0a073422b8459028a22bc3fc824c828b07e42ee85d10492181413e80a708aa116c22b85770e920a5c20e83750e4205140a993432612264214bc9b118f629ca13ec7e1014d07360fc81cd0bba177c2ed80a704fa26c454f8ab30fda038428b894084fb07340fc85df04fa14544ce427d839a07e42ed89dd2a0e147428a8936839b029c3f085090b2a145454c8297154609f42ca8a990c0a17b44ce85a103990a5e2ca85151532142405387730b0251b454f87450bda1e5c4ce81e70c06046a138c0a703f2115422d84572686106c0a983b904e109f631585fb014e07e422a845b08ae16840e6897f2686106c0a9930904e3154445088a90aee1d244e741cd8f32029c0fc81e704e2046c0e6843107764c243a2818d1bf109c63cc845508b611640f388b5023622943a4855102c22562137c18b15110966372874504b109b622d84590f321814433425988b6115c22c86030a0654cc2bb411b88b6115c08d42538c4217b49a187ed03d21e7426884fb0ab909363748502849316544f341f98b36278a0fac4c908a61542053c0a713a9073622d845703e9029e2d0823f039a092412680a70bd214b42f889f6814f029c4d0859b03f22a9a126c24d13b1092611f80a712ce14b42f489610be20922126c5150419092628a820d12f507362cd82490b2a093454a8abb158e181428a81cc849b029c4ee950708e227cc20f81f78bba07dc4e54249814e182c3ea832913b908fe190891c841b181c0e6c45708b207320cdc88b033508269ed93210c76002c23b41f788aa116c40c87252701046e08d94b08337115422b80830951065e22a845903ed029e22a845913b2148405381f713e5029e053897f032e54744f14197814e25fc21185ed256a054c10480c113b2148422a845b08b2176c264888d1122241c4528dd70aae27dc390820c814f029c107819a814f029c2f181e713ee10a43cc845b08b2181c0cb423b88521ac211cc50508e9029e28780a6833716844a540a7814e10ec18789c6814f066c2f1845508b227cc05382cf084208e444b84c9019a270211cc4090ffa20d438a8a1f072228620cdc45508b2066a11bc6e911ed07de20585e103ed08ce390854e83f3115422d85df02c21e541d541f78d9a517a0fac11b115615e20eed4d30da6240444984ce83b3181c22b84590dd238220e7caab2a0e26a20e6cdd70dd222720d6c95b14fa53444cb419d8d9a27220cdc6cd0f69065e43286e0831729dc4999507132d056692388b482af081449c408181020e840e641458aaa169c2ac412b88421ce40d641219b7a1d040904125824a49b424c9288824b129424f9258824711bc5d7411f864e295208dc45908b6218a08bc4372a1d044e20b829a821b206423c89030b5a22541c1410b80ea3352084c4df1d5d03fe21b83b72a1d03ee21886312a26097c1fa87450f760bd207ac601191903b616480be81bb541c34b94d481ab1f5c27740d18faa2152062c6e92555030e15283ac802300440ce40b580220e2a053c0110235026600881dc811f004406e408d802237f2044c01105c90216008829680fb004413e4073802209b2034c0110491019e008819a80cb004452240638022062a02ec0110245009e008802680b7018ca08401180b60c54008405b810a03b44e94059883e11c202ac423034901460578116803f10bc00f403d8a56483a01dc5d7270e206201cc8eb0b9d00d621d803a8063428c084906a805f17d43db402d828601743f2400780b246cc0039197005a12947fe84970072468a016c02d1ffa00bc02c829f236500be01788dd27da235c37e80352346001c8cb802d1ffa00c402c91b303b2428458a8b45237e1a9c184917c806b001c8cb802d1ffa00c402c91b300b64a8c46c88dd25fe4fb4403808d0976041c2af8050805f001c8cb80592366197c9e386af234601648d98689005d00b602a917d00da00f4a3990ed005a019c8d180592366001c8cb92a311b24bfc4048034807b00b402c91b300ce468c343805522fa001c8cb82a5055245bc8c5803d25464cb42d4403d854a45bc899806500b246cc3438007232e1c3401e865f1d6a3ae495188d911ae4bfc9949377104e08dcab48489097612bc29b90690c064f9c26680a6805b01648d9802d052645ba016c05522fa01b402c91b3008600b2033c02f00ab01648d98287000e465c02c91b300aa428432f87c30dfa235c0cb405580aa46b409885350c52471a02ac059039d014629891ac8067075c2c54007800e00cca3791b28067001c027856328ea00ca01ad1c30f02471a017d3f922f900b613c829d00cd001e02c91b3011201648d9800722de09c40194007805a428402c8051006a02cc7fe800722fa46cc01791a3093e1c4402d91ad11961c2483491bf016a04bc039402f800e45f48d9802f0d4e0bc4a0f4051a36600cc11f8088806b1c348d9402d805a45bc02c91b3006a3ff402a870d0166057483488cb00a21c2424f800b237e15c48d14035808a014401a906880a30a4c330810d015e0b5408b870d097647c4059403582ba00ce38680b2805b43b433f8051006600b48348ffd006a468c27c946b2359014633f805100d23ff403e82a5049901f60348ffd0cfe01648d9917d0f86212c4098035234613e48d6823f06fe51ac05984bb20d2)))) (q (q (ReplayFast.packedGroup 6 0x85c2ec81e708b611644ea89f712961e64300953910ca242c48188b1138e10cc44d89c110ea27ca0bbc0a70236084410b89d5157a252a06ac73d141d02d608d851913aa05dc053811b0bb205f430b87451182035498280b482fb029c08d85d908b6115c0e88e8682ef17fc08d4157865e56d20a2c11b014e377c0b3882f114a081a087c41d0fa61eca06dd2e909e1029e06d897f014e046c08789e7028a16644a541458bae18043cc845508b611640a2815723ea18641ec88c3257e1e9c0bb92f51d36092c1bf8e8d292e38d419f89ca82ef175c30c88c71116115422b891d1d5a27620abc21b123a4bd42eb845508b2055c06081ac82af4bd44ee92f30be618044f1850d033505160a285d708b6180422c879923ea0f6412b83dd0e0e3c920a2c21d13a9043e06d8177028a25c4565811b014e25fc087893b043618040ab8abb1b2607ca087c0db12fe029c08d81451596043c0e74157840a055c541410f8846180422a84590baa148c087861503ee2aea0a2c177014e046c4bf817d13e605144a5818b040a278a0c5c6011636272c0b181f2828b4bac060860108aa11644a5821b123a4bd44ee85d5028905f64f98177014e046c300897f084607640a981dd0316083411981f308e209c4106817d10da146c10f4233841a117a10fc429125e089448c420d843e0874a838918840f115422d85d30aa1062e21481530c02115422c8207041a175430a88c3111e062a106c967043a07cc30e8aa7119a05f43fe822514ad081e28689dc83bb029c08d897f03ba29dc2ea84230c02115422c8523021e185453e81f79186223c2b284c683bb12ec137831b14450766a81897e82ef0774053811b12fe1804103815302ee076422a845b13c6174c2a888a311861854292826c83bb029c08d897f03ba07dc103d50313e507de300815302ee278c0f9c45508b6174c329838283bb046c4bf821f03b327cc48e94d12a0e278c4ee810f0a3e31720cbc405046d05f629c85f30e8236f40bf898502ba15a205ac6e502f9029e4bf80db016a27dc05389e703022752053c9f3014e0c844f681d90a46065a0ecc5d713ce24744ee81d907c611c20ecc5ff0eb218343e686e50a322ccc0be41cd8bfe47d205ac0b50f9e27da05ac9f713ce1eb4a6a84231c1e17e405a847b25d5043e2ea845508b2043c0c5ce590991043e22a845b1122229422e40b58e5a19d431b8455000a18d422b875905f6043c21d80b503e643cc92b9211249e1d2c17488f12452214c1b5828b273105f622b84590a32140a06dc0db12fd056641288ef0e9903be4478b1281b705f406d80a701de5344665815903162acc2ea8ad08317029c2eb85e1155d05660e689f281df036c0be81590316046c4f1950325d6054c060845508b61544453889301de27720c5c0a703162afc2ed8aae82b3029c0ec85d10b4a16ac6bb92c702b22b420ecc9e313e60734a7a81f6839b030422a8459035b27040ee89dc8317174c2ea8aa682b3029c55f815914c905f606d85f702fa159c07092c725d6299c0a989f308b6278c23c89ca82fb036c0be818b040e24744ea83171381062e4f189f326ae07da0acc79708aa116c22c85dd0e4a05620bec0db02fa081ca818153031617f421e84bb08aa116c4f185d30aa2228c461826d0c2905f60be818b814e380449e417d81b606c40be8933035a174c0c58a8d0bfa14ac30a88c1260a07620c5c5d30bfa115422d852b0c2a230c3e788a304661eb20bec0db031653440be418b843e24720bec1570bfa115422d8321128624e43e785d307061eb446187211dbd036e4a580db12fd05c622d84590c3205c446083db07b2219a0abc5190419036e2b5811b0bfa055c12480db13aa062c4f181cd043a17f40be85d513e62774a83823e839b1fcc4e5418b843a115422d84590f2e175c20591f502e2073474d81b70ac638d20bec405073e05c622d845902a20f741ef91f481b7106c06d92b50be6278a06dc5fd08aa11640b880db25ea278c4ee85f30baa4bcc0608145828a062c30a417182fa278a06dc153031a106c21e818f0bfa278c48e89cf0be61fcc0b8821b25e6272c060825913ba036c013827d04da187213ec21b08b6115c46088c51152163474380810e8a26e41db951a84b3115422c85d50a4a18640c5caa10991055e124811b12fe115c22d85fd0af222ac447845508b2096410d821d04fa4bac06081570316175429184c882af0a5c97a8156852f277497580c10bf2115c22d85fd0af222ac447845508b2175422884ce84fb115422c89e313e6275448e85f30bae4bd497989dd1382030436984ce84e3146c49c426d93ba275497a852b1239096608d85fd08ae116c2bc87f7118a093628c861c8493150c2b581cc83f301bc79a937a823f0ed408f41cd814e168a0cdc5d308aa116c9388153290d0516053850d13d9046e4f680a78492046c0e680a713ee134412c85808237029c0fc845508b61e641248605028a079c2ef826d1142046c2a8854f0e92054c0b38721139e283c4e5414592fe09342f481450492181413e81cd014e07e422a845b26864bd40a989d9123a09c42a8894b0336229a126c145049a27cc4ee8145014e07e422a845b052e2244452897f0bda532c9a14297839a115422c9436849b073405383750e421ef436381f908aa116c22c854f114e224c26389dc828b) (ReplayFast.packedGroup 6 0x10cc1178c9717821f742918783086108be219822f020a2efa117c6010866084411787dd1cae1e0c38c82110baa23044618907105a20fca768c4a845f084438c80a7118608bc62b42f58dca0bd2271c1810316184427182111782180429188bb04d1138e0c084e31782180495880a708f9138e0c087a30fde30d4300852308ee044a237c2111781062e0c5818108dd13365ae8211176d11be23784cd187d137e581821b16b913362378305185511be266846f1891133e57c821b16a511be2668b5308de13340c58211175a106c29186010baa4cec61c842d0c2a230448383ed0f7d133626184c68993175444a886b29bd131e1828c348987148c0ef85d50c02245225ecb41042a2b7a259c601004905dea6986d3019a05da254cb3b16ca2d54a6b8b5e893f127c77444a5a5f20b32237c4a508de062c0c08c84894b11bc61f818b0512128e15182051acd127e1028bfa88df1434237449b81963bc224bcc9729a630d2063c5ff018d11be0c5846f092e06046248601188e0924610449783160604308852f02061bb48d544918d162f0222cc45916cd11f620b847c89172f040ce8c968813102425c44898d422c4223ec411175d11ee5b28c5715a62efa23cc6cd0da22e0223bc6cd0da230ca237c50d03161f7430889aa88b32f04218cad318b11026361840087ff17fc38c43ed8dd231221ecc52718f10e2e108838a86a3146c218412188420482135c70f04d50b7e1a882de851710dc145411b8bfe046a170c21d05c1055e3aa8156839b10640e64019886e006204cc43701310dfe0d883fe863b109c2148c4885f7175c205815085db0e6420442598a4631b20c5c51905f60bb40c58459187e096462442fb98760bb618782ed0baa31b2176c4590316549c30d88c1120e1bc463b418b863a062c1878c3e83170c7422c837f05da062c62342ed96a60d343e78c3905f610941cc83e3034a3104176861d175a233458c87fd055630da1bfc30f063b0dfc22c831d0bfe31b40f2cc750f2e12bc30d88c3257e223c36688f3033a079439f94410f4a0f645d98c4d0182218c4c2854518dd0dfe1bf8c3b069a0fb222fcbb3107e31321f6cc6d0bfe11642ea861b11824c1437683ed01e211642ff85d50c22186c46093050dda0fb4171852f027a46ac5e2917688bb17542e98ba088b7101c5b444098812377222cc453043a115e1878b5288ab363c074818688a730ec228c305184d05ee20f817b040510f63668d2288631434598437f9d82566430885330a360c841bf442fa4f64a5424b925e84631e3c3c582b880930944026804904610f7e30686bf0ed20f7a1fec6e906cd067e0cf879287f33e6400042898dd60a221f6c5ff27bd072e41481ca879f0f3c15f43df85e20e221e2c5b527fd048e091848104a6315a0edc53b0eca076a1dcc1bd1f910eb631f86470d690e9637c947e872321f4135c7070e1a4a520d1c26b03465152198c33123690db61b690a287170e0c97c866286ff040484d836d81e630ea1acc7032369028e1938761086e0ed4051944706b237349af436b8a3232621b4c61106cb14cc28c91ae86c710a42128c6881cb039478940898bea02221a6c60d0f9e36821a4cc6f189a0d1e6ef8bb2868b175c2ec8bf2867717642e98bec866f17642e98bb88663125c8d2432f9ade351c6ef8bf486131b3472742f58bfe195a173c6c1017612e2172c4050dd20e7c47b42a78816109415342e18852089216fc091068d0b1ea9183fd193e4932161c429085e3e72086c1630219049609283c4833f18ec3a140a3833e028a155c40507210a9e2ff82a587320542151c5d30baa31fa14fc4111cf6077a14dc395068903be077873e852f18040ef852726964d6a146c0170016061a145c25f077a36c213ec6d500cd087e10f885080d301a48074267980e377c6be41498876108c0f4879b16321f3c13e87ad29aa1cb439a869700e6099c99f8149066203a4118427d88461f3c3d68b5b010a1cb40398757201d09c63a880728393058c0e4426f876a504a136c5d90baa2ff212cc5d5028907660ec8b0684a7103c0ff424b98a61c946434237843e08da124c5d70c3608fe97b94d2805b02ac1464005800a00b2004c005001108de00288b684670014467421f800a1fc2106c747034d081e20c920483ef057c0b08d4c83a3074458341f38d9a1784484888d1126241c4808a752835062e205818a83cb104495841dd8bfe00f20ecc32118e1074618d8c2e839f106c9b441cd886a1f5ca7241ad864e1a2a0cdd1bb0fda17b40f4879d0c1613442c0946d09f6094c38e85ce83270a9c7a381e482fb10d419b41779ac21cfa0b8c431076e0d020acc1130e0e3c6a0a2c5190dd23c6a08dc6cf082a146414d40b594b21c62053c3c71e2d00160538177023617640f3845b08b200144f3814513e61e5c0e64005814e02d44ea817d02ee046c2ec8637000a116c31a84570bfa13fc0b888c1118622a441685791d0e4acc1b68159032505162c9817d13ee1f3c0bb89e3028a272c210811b033617fc1c1419b816a27540be89f70916273c2128177028a272c05384090236176422a845b1186233441688a30ffa4acc2a7844302a61c841c7835907da0bea05ac19b087a05dc0c080b513cd066e0be89f6831717fc958417d8236029c2ec817708b61164a9c901282ef05dc053811b0422)) (q (ReplayFast.packedGroup 6 0xc2412c88c311464afc0e785f908462c643e781a526021eb439084650d764cfc11284251896390c6304225844a14e20e7c1cf07630c6461943778dca045a184c319185d09662fe861884970c6418f8c0a83ef0c6461041c9820a03740e487cf043a184412541c981ba08742ea80c703ee07242fe861911864afc2d941c9843a2f640e48c0483ef037408280c704b208742ea842b118620b45ed88cd0ffa2da438a92bf0a1a0c3c0fb8543098e249c12f84c3063e32a212cc21d0baa0ffc461882d257e1c541848d1e8497148c4d541cf8baa0c2206ec61101ba086c2928105039e041c0f2c5330f9e46ba0e7c0dd020e073c0c585fd0a4a086c2ea81e4839f086c08381050a4a18443eb898a81bb03740e7848304964bac06080c718e217f461380ef8baa146436880ee8497031c06e81cf18e217f412c84e6839f04140e680c7020a092c0e787d3016e11120e7c0c7020a073c2fe824b0dbe0ddc286841b0bfa22ec36887d7261206a4633818f22b10dde2ea8c330b56308a162c523270d092e0be847c839f2c1c0e68c2f0b461b4429180b7191e534c47f8903114a22542ea8615099216b406092711bda054c643824b0aa50376082837701ba2c640e74121864e05fc4c28ab1076204820e7c1cf0baa031c1628c7086ef073c2ea80c718e217f430c88c3257e0dda162c5fd0b05073e2d480dc839317fc0b440dd8baa04140e480dd039e17f430c88c311460b1421187cf1c1e1eb43908554858b073c0e480dd05890dde2828c74858b17f428c84e6839f072406e80c718e103760e78104816f106c21a81e90f3a1f4ca6a950325d64b0440580dd283e02dc277840106ee0b121b7c7d72409091630c88c3105a3bd20fdc24500e507262ea80c70392117c63841c9820a031c1b7857303f617542fe8619118a1634461882d040a0f6c23d8baf1772063c0e443db883a38b20fdc5d50bfa186446188a3105a230438a81fb107e0814678436f818e0f6c2b941f7886220fc1b789c882c707dc5f18163180115ce2ff85728b672eaca698bbe8b57148c9c38e2288fb08442ea85a3177e17f4291938708f916a60e681048ae7175438c88c3105a15ca23dcbb1107e312a1edc5d50bfa186446192bf0a4611f423d41fb83ce14dc6bf81fb02c20f6a22fc5fd0c32230c416845e8b4b0b24117445b863a08921dbcc3508b631a2082c105076e15ee18c8c348adb21c444a83fe898f0c2467343b7876e0412261d2bf061111a658e871515dd047e39c811e87b715441ed8468892f063c57e44598e9215ea0c5c0c703a10416063818b08b204146b885d50a461854461888f1a161b4445d873f1cb235d2082c5d5018e3d5c291861511864afc2618433020a125a261c4c71891122e65a88c088b3122c06386010baa148c22c8c708917062c24586010baa148c26186151182241c0ef85cd187210cc61288bb020a319a261c0c70986310c2018c2f062a3062245c18b08df106c99d44598c2a23044618907260a0f763cc84af0dd24b74a0d85030ada0f74431418b818e062c648846f18ee3d5c2ea861911864afc22c81a9091631a40c787dd22691166291881f08b1062e0638f570baa062c24185839766146430d88c3105a1c54613418b8f32031c7ab85d50b06143430a88c1120e4c1496e941b0dd212bc0c5447d88fa23ca2c1c0c70b463d5c2ea85830c32230448394ed18c5168e1088bba8b17046c61745838baa031c7ab8619118620b440f8573977620fc629456f8b9a1bc45ef4569aa7a4efca814555989a390c637418b8a060f742b68866818f031c0c582df863230aa137c39f0aa9091e3b0843703d2107c1da8099064e0cac13781a31b5a01740d0807d1b3a091c013835705920b7a2b2c42518bd157e8ab88888ab317640a2418b8316031c6364555873234ea24fd2bf0ac1062e24f818b018e155224fc49f018e133224fc0c7093e2d722abc7dd1b1d127e0638181190a062c063849f0aab100c2a7cc15062a30aa24fc49f018e146495c86e911860d9c4168c5f103e15165db883f18a107261ca81c88a8734042ff92ac876f175410e81448483090416040fb876e03ea0bbcad7062e2d42063c0c702ee14ee5ac831916a111562919387061105de0c58433020a031c0c5843316a205dc59d834107a20c545a7417782ee2d92222c4230bf24baca9e95031c1e1152203c403062a3bf21a6c321184d09261c18b04845f10dc9d040c7818e0d34063822f031623343fe8407088a14342ff8248880f23343fe88c1120e101a29cc3191845101e10e85d50a720e646ee84071bae30d229cc14518d114d618c8c2484930874124839914123c046ee4249984a092463340c78baa031c288c52305eb17fc30a422f85ea08bc1a6c21d07fd08be17a822f0baa148c288834d2a4e1852288c22f0a4617fc27342f58baa062c46088c3119a4c1495f87fd018e0c2418f876105ea0d3418c8c0b186a006428842f58ec230741df8641022e03c417a451d80323632288c2e11845031e46192bf111e031c117850518ea4bac61380c129b11416a698c2689ff03dc07c80268757119ca2040c7845e120c06383ff118620b41d584f986322eaa1d5c3ab0e2a13de2c98c2c818f031c77644e798ea22ec613422f831610cc117930b0f1e0d02271d4ed181d10c641f871519ed08be0c084e30316) (q (ReplayFast.packedGroup 6 0x2efa282c13b271204fa27ec12b16c11146260830f08a113ee5d58561177d13d659d8b5110ea2d92277c5d70ba6322a228c4510981139e2cc80c6899f14649078c26898f0c3c22844c1986e122e26380b50916073462486010982308426f8c3c8983311c1bc848b899e30ec10b8bad26ae308435c8c3e816b130427380b518423124300848b187902d66238c2118922c6c1de8601175a02d461f44e7839a130226fc5d70ac2149c9c344cf9876311c10b95091759131e2638c36899b0ef409544c789822d4c0b884c7099e016420944c7839a31240b883bd188e175c20c84c7175a4ae4300838b1882230c0d6859318860ebc61c44c78c020ef462392f515f200f461044c3835a230a260c1f71875104e1088bac8043104c01044bd80b24dba259c575000d0b16162819c895317fca6744a3897a084410d8aec8917149c90744818a3212ca1e4d2bf105a105c24087530f5203040a986c707910d76295835d2a69121e2898614890b174c0a2447d8bb2455a23dc21d029911e62ff838a88cb175c2ec8be4884b15d48d2440b97ba17345e942a58bfa11520a6c5fd084a102c2eb82a4808f1b8c02380410269000e12f8437077e1d6c3b180032a26045c702807301ee03e40a686b3004e027415f43cf8f160f3a0ccc1991c1911661f29344888b407c8c481bf2209051e0a3939c885f18ec9718a0087ff4f349dd8134872f0b7c02e416d98620e5ca6e816c877b17d42ab439781d631ca079c3b501e50b2e28a862681e71ce419380670a3902160bc801101e501a621d87cf16b601a404283e5072e01cc165805c872f1f3c396934e80d3191437a806881131b5c044428b8a4213f2024c4230bf2538c02440c98f9e032211dc441249108de04a802683f70c9c65241f387821d6c73b80a10006097c43482b70516045c07b81fb004d066e1878c4482f3028409a416d860a31120abc16d02f2009a079c3bd1be503ae18c8c30819336843ad933f078216f42da86f50de6055c02e87351cd61eba062cb630a76031406440cb81e62d4a064cb5d0b36066c3f080c916ca1b3406540c9833603243f680c116ca07cc56b40c983360b945b38b5f16ca07343668ad71676176c5aa80c90e4a1eac970817281971b7c07580cb2115066e5ae82370fbe03ac06583ff0a1e188484040c596c616540cd853b16c631745ae87e104761b7c23c80c5034a2d8423f928e818b11e43dc8103018908ee3f093b90f7208ec3de820523fa040c34b91d71d5e4f6c3748521085e11145a8879916762d845af839716a911163f681330249066e29d8b6318ba11145d18ba716fa11fc3b985810336073436f8ba50b364aec5a38b8d030a1b3c5d08167222911165b38773033607342cd84a916a10ffe2f583fe8863180ca8a43ff8fb614c431543978c0a0e5a1edc30f060a2dea1cbc1e7224214dc260434f9582224c48089c8844b1f4c11242e583362d9a16fc43704be0efc0338db085472cf41ce8b4084df09bc1cb932684df2db41ce8b8681fb03f48ec41a5834a4f6a11dc7df258108de3ed8444834b0e9c34f93f905ed032e0d280cb01922cfa0d2cad5019a2b6a0cdc5810c1613443ce81e90bda1fb40cd946d09f6545a0c5cbff0d9e2f5a095c1210256043c58c818b021f043c06e80c702e208ec64085fd18da159462f839905f6320a0b8c12b039a0482095c10f0242037406381a503a204ac11b87cf02e108de06e84de82e306a40b841a58256043c09080dd018e06a40c584230bf202dc3e78c8102fe0ba489d826f18d9062e08780c70352048406e84cd0f9e32040b8c17f226904ae087812101ba031c0d4812b043a32046418c6d02fe1b7c61586cf0fae4562095c10f018e06a409080dd190231440bf812b18da1594137817082ff063c62f41718bfa10146b3815082571f5c89a410f81ba05c411d810f0256048458c83da82e30484087812b083e38b2087c12b01ba043c10e8c6d02e2153a087c0dd021e0b7c636410f8946048409583db016e062c28c861d1186228c2fc810f0e42108c06e8c511c86069463f412b81ba13341ff8121025603745db80dd018e17640bf4197890a121c11b417f99020964461882d0a89048606e8c8501ba031c3008459086204840cb821d042235946aa8beb07e60d3ca818d3f0a6e05fc6b1419781ba031c15183af1aaa15645f48197028a174c17241978c0209bc0cb8d3a875f18042168749069e169c27a42e58fe6357a151cd650632344a090c0dd0862048411dc21d18d90486218845904760374636842905ca048415184391e4a1d143758c3f063e006460a42e581ba3144136c60105c908ee136843108b2037411d811f02a611945db8259075e31b211dc23b08cb17645db423b976e31b411d8c5084db10c406e80c71aca09b40a2443181ba031c2328c810c02037423d8431099911ee300847b0b4e0d3c62f447b84b2122c62f44659cae116606e83db043a1164636445fa5be158222cc3db01ba180406384cd190211bc218cc5f0b9a0fcc0c78749121a31443fb87f3259a31fa1edcd6707b6037412c8c8311864afc2b08c2a87ff3ba406e83db176e096464188c3257e21d461543db81ba031c640434f8b9a063c22c41ad876a06b2112c435069e02da0e7c41b2409072623f8d52820b063c62d40dd81ba08742b680c7020a03740e4821d0baa) (ReplayFast.packedGroup 6 0x3a40fd837d035d028e21e8d18800b028c00280b1186900160518337000a006403e80d31849028e05180f306322eca051c319066e028c00240f3800a376c00c40a3803201f40518c5b077a20c462f40a3814603dc7ab861901e623041de890718ee173463840f78b320062079c01910620366a798c6c81a710b41eb407d879a10843cd807d023d02c600280a38c221f3c0348a60800b300c06c80f3185a30cc2ff8bab082e079c4de801925624ae428c88c11186044c98288a9105a4afc36586c903fa07fc051816502b6152439185990c6630bc058819701a615e4408800504661b9c28340f382360064a7980d481b3041c06c8bbf0a4a2eaa06cc0d906ba54bc20c852b0c3a23044618907035a309410394ed18690366a97834c81471f9c7bb8baa8123126c4438c2a80fb0c9c68b815703da1692033c469166100be0bb8b58804303dc5b38cd316ad0066017801901b217f40958b5d16ca05a45a84019805e12fc010807d26aa054c01787f309de107c0f483330922024405185ff076e230c45192bf0ac216e46178c27029a4b3c18f8c250e42302c21b8327076a00646d683570486019a051c3330922091c08d8c27054e3092048c0f300fb00bc25f8021160200bc19984910122175c05185a904b22304461890711524afc2b0807d0b6a17341038c3480fb17f421983c7083e07a419386b71b5a01f42dc40a38bae4bd419984910302164c12380a3186a2bdc612852b07f9028e05181dd1e9d028e2b08903112a00f41244091a5ea2c041998491161614ac0518c8f0bfa187446088a90122081c1cb4091991e10cc1e3841f03d20c9c35b8dad191601f603e8a0f01220fac0c982c9004e1d145ca94ba81474bd4585852b066612440c082470aaa325c1fe8c66804300bc25f83330922008405185ff005e14340798159082a30bc6138bab186a10ac8fc814d118630b4612873d076a1d6c00c83c882b314343008415184e2eac5ed81590e1e095a079c02f1866035618c8c748147028c2c980d502362eaa06ac11b08f230b2051c02f0a1a2efc61985930949008601781cd097e1064017850d075e028c0108c2f175630cc261825880433d5c2868415191e2efc64b8259059a230c06a882d0041028e1d78327078e10640178333092209343b086010032028c0798aeb175630cc39e838b1859028e20c873b0b26028a1d7c02f0a1a12dc7ab8397082a30bc61283af186910563fa8560872f177c64742cd872e0b3420a86cf04ad12de017824d0c0203cc5d58c33071613da1cbc82d106a230c48283830ac2322a079c02f0b2603ca126c02f0aca325a079c50d094a046c5df40898e7213a40f48421086e0c9c1da83571b5a19e4044402f86661244393802f013304ac29d408981320ed4193873908420e5c575402f877a14ec2fa8089066612442108739005e1b5407983bd125209343f984b7063230d42428c2c896f316c63b82ed98de10b42e983d6849b17d404483330922108439c802f0daa03cc1de8929049a12dc1768309085616ca176c8c1119a241c3fe82ec896f16ac63843b78706096464342ed876e0c6461785cd1849093604484210e7200bc36a85f50666124407983bd049a23343fe84b7184a309c1768baa896f230c41683190b26169a07bcb5d16ca534c5a840d9818e13f205fc2c901ee12dc06c80be8a27349405440898c7618f404444f58c3e1bda271c513181512fe2a28b50845f138c60f4091864e08bc048835687b71f3c25f42078fae081a1adc78506b5090604e8240877306dc1dc419da2a649040db911c81bb007c260849107b603742c181cd16ce0f1c59b890b12224afc44a85eb167613d45ae819d29222d9227ac3bd09e917ae2fe8b1b0fe64bd4277949b16b9160e0e680dd16ce2d2c56b8b1b0fe613bc2fe852b122a2cda1edc0dd07b513361828b5081bb03742668583039a08445e08b370bc7242c2f0d2bf09f5160e06e81cd0242086c97a858281bb08743088ec1097a037463645bd8c7e18ec3b5455996ae17345b344918982007c2288491039a16f42ac851d05122d9a2acc7f30ab116f6102855996be17044608907166e2d9a065c0cb15ad14762eb85d91699124622884c1003e15642f0832702560ef41e384190ad616f406a86b7032614343a282590a3a3ec424888c28b7b178409583bd0b79178620c8e2c8ab304ac22884c1003e0ef40e685df0bae156412c45df98ce0ebc64b45bd89de096428e85598512230c95f8558859b2efc64582cd186516e62b08c2c8b6b158461245b397820ebc5d845ab98b60ebc63b45a798de0b345d945a38b462d8200fc01f0b4e13022d4d2f503a1169e1828c2e842b08545e04583860a2bda00fc599003d0a5e64b8297191515ce5858215177d08de04d82368adb2f0458688e7186914960ee8ae886bb2c2c619835d177d007e22884c1018e0ef40c0801f25ea14942a78f8d03be242c95f8561003514960c080c7077a149497a8555051215965b38bc10aca164c64645658cc620d448285598ac230d2292c5550a39007e06383bd0302007c1828542803f155400f82890a4a30d200fcb0b003e325a2aac59309dd153e5b28211177d151608d8b64894b046c95c84a51915150e5a8821b15ed14ce5b2821b1615149614481dd161914761448c968a27158460e450f842e2eea286c5d70bb2))))) (q (q (q (ReplayFast.packedGroup 6 0x1664165811e8193019c63b80870bb2009407886e90bfe31742cc811f05962264044409b80d20792048d29324b6131483e40879766019e074806709f1021662c81df0981019e10b85d9003e0c646118145257230d42cf80c880b322542884025804a3b3402c809106a217fc5d985d90c36230c41680672a5202140438d048123016401284f91d9a176404885ff0489024604880e4810b007c0d64059804a01640428bb300b301640128ecd0136176400f80df18462bdc23188c3105a377c08940dfaa5e046c1878b0b00d22be204dc32115d10166012805917660216613952f15fd0166012859f1d9a13e42ec801f0a32016429c407d9d921b44066896301bd00962cf808500fa00945d98c27106231b203ec085004a2fec03e809b046501f611984f900fa016630e88c3119a1ff402c40858c2206440128ec90a462fec17a8ec90da2055c5fd88c3111e12bc1458c5c804b0094042801f06763134087882d01bf230c0444025810a0cec01280898bfe5332012c0850c22064401288c3257e15840a6806908a50216012808501120cdc04dc09b2572032646188cd105a1ff46ef82ab18c230b41898301182e07cc620409b813608045da409b9756230c46692bf0ffa13ec1558301176203245d64089803e308c0448201189d022646192bf0ac20c0462b8069098102163088319032101f619b807d08521c2c792407d8a4e31f2012c519004a01f430e88c3105a08fc087802500fa08fc30e88cd0ffa230c19b805909f101f600f809b00fa0ceca938615118620b404280a1026e03045d9817302ad021604d8611032239fc8038ee480fb0c7c7428ee480b320b40f38ddf04a63ed461681cd191900962cc85ff003e01646018615118620b495f807d004a0224060812280fb17fc6018615118620b403e80df010a043e5d98ddf18dd02162ff8c030c2a230c46687fd00fa18443f180df257e0aac08783c1231a0e7404284e2821f17fc30a88c3105a091c0e481790182094a06fc01f18ae035624f8c2280fb18440c88159010a085202cc6110b32183c029801f0bea016403e83c10112037c09984d7002206240f14089826a02846c34025821e0cec63b8025187501f603e861d1182230c483882d08a202240bb80d50ade0592044cddf011101f62ff801f0136043c19d807d1765043e10b833702aa00945d6409b83fe313202cc5f50c2216643078053003e02fc04d80df0266135c0c480590492081a02cc01f048e0f540ac861d1182230c4668907105a1ff40f1818d00b2093413381fb021d06260c481eb285d01664548907003e064c0fd819700b20cba0fdc2ab0a69064e00f819303f611fc1c0415982b2047a04dc0bf0b3205e412382490136081a124c5f50eee1dc45ad827d0f5d091e00f8249023e187446088c3119a241c41687fd049a099c123810f821e3562126cd4d1aa212146a04249847e056430e88c111862334483882d0ffa091c1a38196848f0d8c20282ab088607241ce8ddf1989056619b8158847f007c6268233803e14e210ac3151dc9081e1e08e77086e066401341ff842e2eba04dc09b026907ee00f8c4e83bb2c7408d8b34839b10343cc8429066a1d7a0e4cbd306322f9a0d7c1e7050106b6a978cea8113079c0d68d6f1a5a022468341ad835a346c1808d32835b06b40d78cfb060234a20d7c5cd10660aaa0d6c30f1a69065e6b7810f1aad064e69e85cd1a9d05de5f78be106022f620b2c31917e9029e29584ec811335a41408d5680fb01f404483051a150226240807d881e079c6978d2719c634b43cc82c3064a53b4485882d101a0b440b94059920e22a408781651ab1007e002801f0bb2174c2ea807d0112029c3f9805916be086c58240a7800a01f4308936f0666029a044c12b168e1fcc5d0407d803e174496385d30bb2167c5dc401f800a007c03e8ec100fa05dc063812b0666037400f80050c222d445b08b5d26de148c2fe8615117623045b2890701122c642ac4177800a01f4308801f097905960e4838081ab102c5ec407d80fa53d49ab9509003e166462e816501aa320c64081698bfa137a06ac0c10a3e0354a6986d30992240a0b2ced7184e30cc22a8c2a82b7148c641407d800a007c199807d09161844182819080fb01f4308801f000a06442cf859902ae047c62e85fd0a4e137c30a814d118601a41ed888f1d921b1c1d5415582aa31da0abcbb9042e31ba03ec005003e055c30881910b32047c62e815900fa137c0a6415998ba055c0ac8911112a121a0accf65042e3d9a0abc6012a4e055610b8bc0829b31d410b8bbe823f143c638410f885a1ba41274021821e008200fc333003e029e05380dc81ef2bf410d8b56803f073419994f3003e122c18285fd186a055462e40b58c0208547a7400581ee174c2e88005016a006408f8d6726ae143208fc5570226167c1808c6e8227167c61640f781ee001418280b481ef001405a80f7039a131a07bcc35000a0a2405a40f381b22eaa002c0190b3e001206ccbbf007a2ba2058cc67192e1734647400580320014a8480b102ea299c2cc80d9063213bc6198c2b054a30ba06cc005003202c42cc817514ce53cca8480d9184e31bc63a8c71047e1702058c0b101d30c641908af681a7166461740b180320014a8480d30b9602c2069cc2718ea077457f40b1879a05d493893571b8a) (ReplayFast.packedGroup 6 0x224782806703ba118c46192bf103231d2044c013029204043e7836d15fd004e0be801f0026008497a80250302029c04d819f0112007c08d8cf28113004c0108025014e4bd400f809b033e11940448258833f029c00f8c56814f1f5c009802125ea009430880a700364ee40c9c31501dd029e0bb80a70bae064c95c801300424bd40cbc5e11185064e2eb855e814f004c01092f503262efa04dcb5504222eba009c025003e029c00986110a32065c0a484a30135065e00f80f3032e086c57d4197803e048e0918c2281e7009400f8b54814f029c00980f303622d2c203854281e7029c0098025169603662018efd062a03560128b50814f029c06c80d501e6106c1b7801282b3230c95f856115ed03ce053818103a217fc22780f2814f05dc05381490025029e30880a70fa60d9406ac0690025029e0128b6516762b5c4738b50802705f40ac81b101b2034c05392f500262ebc0c08c5718a610ac044c0d51185004e0ac80d9014e4bd4044801303022eea009c19702b2222441688c30422004a0cbc08902b2036405392f50326060460241938bb208442af40898326175c044815901b2029c97a88c3257e113c27d419382b2113c06c80a725ea2efa053c18103a217f40c985d7010e029c1888c20810f021c57b41939616064618d8c328313009426641598fae10d40bb930b004a05620bcd2f50041056600d830502b105de01284be82e7072c2314171a79a203c105416b95ee08d457a4165a7b64aec323819e82b711c49b7415988262d4a0aac3e51edd01d603a8134825716c42814121aa0e02d208fc39f043a109c17d403b804a0aac1878b93170a000c01d40dd843a31d2063d507004102661028b5e80770c7c5ba4021804a031c058802101ba026408f841b16ba2d842fe803b240a148c30a88c1120e11bc5ab85cd0fae2d9a01dc0250162031c5b085fd16be2d7406e812116a6148c01d861516ca2304112890703be2d9a08fc099004a02c401080dd018e2d745b08b3b0bfa148c08f861516ca2304461817d120e4c141ee8b66804304ac04c81550836073c3eb80250162031c0104155804a02640588b3b018e2d842fe8b5d040a047c5b24099804a0262095c025016213345a9402196c2081499d80208243034c5aa411f8bb20b12089c30f098103c61878bac81df3e1460d40e58c7e0b7a06ec45d018903660d88170803306c400c40d38666037205ac1b1024102c60d8812a810b04c417c40598a1a2efc8ab81fc804b167c02c8c2d00b2021457b852b004a02d400f8c23159a30d430080b1007630ca042c059016a009497a8c2b0836007c61183d3159a02149d48c3518660a7c61040b580b2009400f8c231756059c1e980851866124c0694085883a1f747138e1310164ea46058c25186a095461040598636021402c8b04810f0c1457c40858b32007c02c80b5016200945668f57010a317430880d90a5200ec0438403083639cc0898de681b3137c58540b5804a016407280b101de060405a80f101b218042b68c0881e3387c1ae40b598ba15cc05a84de81df02c4072805903a203bc0aa835c81df31740e885fd09be15ca072c0b10b32007c04240b7a9da319a02cc59901ca02dc02c8025159a3d5c077866701e103be20d83d32751039600f8059016e039407785fd1776321ca6b8c8e81df03bc3338bbe81df175425d866702b6056464540e598a617f43338c56816f007c012805901ca02dc7ab92eb018203ba072c025083a039408f4159891a4482072c025083a01641e993a901ca1b442918305175a132c61e411f860a0f4c9d484c080b302c4012805925ea007c6288c7f190632042fe815881630de4012405980b2009455e8c5d004a3d5c05884df010e4e3408f80a104be0f3a08fc315183902c60128c5d157a300c7ab84df0a4e2454058408598a6315c0b48c4e80b3009420e801f0fba389c44f83d3101610749d48e131c4e1f7419b85191eae185446088c3120e215c0428059176e32046428c5f035e30fa02cc5f50f661c84081822f046a047c9048c690dd630e2012c059004a309a064c5fd18e100962cc805918e217f402c80c9004a199c63a40258192009402c950325d603040a994d118de059463540c980b20324636411f881a08d408f4059863205ac619801f184610140648c2b0baa23cc02c890282d7009418c80c918565344a8192eb185a054c060816518b90536300814c82cb175428f846702ca230c30a85af0b5a07d20b2c88f114618b20acc3d90075055e3678d7a8227315c11a8c1c819303240898c2681930c8418c80c915ed055649f85c082a3046c59c414d8852054209bc59f1915048e08d8c56823f0e4c1a141138632032418d8afe821f158448188950bae0222064c0252a0e159c00f80c9184630cc61685ff01c7146401d40c9804a159ca8384ef08e20f9c533816b02a6038c07080c909fe03c42b080e511fe22940878725022616b42a94113804a159ca8384ef299e1582087c305098103c61828c4681cb0c1462040df8dda0fb2064d2cb004e025409a4087852e311a03ec561192d019e6b6811b1a0d009603385ff004a021c2ec801f0a32186c461882d0b3e0d22012c067004a31d404385d90c2206442548560804b021c30881910bb201f406480670bfe146401280f118ba01a461d86ed0b3e31bc9ad88c1260a)) (q (ReplayFast.packedGroup 6 0x7e61d80d30026549c00c8c2708be22c200cc019000a086c18d80d480330064002801f004200942a740218032007c01094dd004a00143088bad0077389c00d82ff01dd008600c801f000a184402c401f800a007c0108179004a14ca010c01f000a0094053401f8042031c01d8b0709ce007c024803d15f61f74201950102d61464000403d818e021a01dc025018e007c72b800515f62b5c1f980f680430014063808880330064002821b00a900660098069003201a401280050026031c7c640199aea05e46044005800a0064010803b007a315c20b82570d9e308a01ec021007600f400c85d90a321ba41b38e57189500f60108019007a17640a28c4c8077008401e4019804200645d740218076180401085d90c32230c416888902ee00842ec803b0c021864461882d1bbe222401280990042176401d86010c32230c4168ddf111223343fe88c1120e01f401280810b9a0aac5cb8593173102060128b8f06322de2010c03b0c020064040802129ba026a03ec03b0c0201f42ec8619118620b444481770076180403e85d90c32230c41688891cae00940718b5880fb00ec03e86010032020628681970c3101f60408205010600ec136807c8137006427c8bb28103395c01d802500320cdc0408bb28107009400c80831692026c1028b428137009400c8319167d020e01d80250032174c0408e57168500ee01d85d90abe0152040c429080a00640108439029a3c943a2838f073e0ddc151407d80322eca01dc01900262f0200cc083010205e401d809b003201f46a285d70026351c300861911864afc2b08cea80fb026c03e8080810700ec04d80190a710206040809b003200ec18d8c22810300ec04d801915f500f60098c58807700ec04d803d002615ec01d407d8026048201ec86d05c100ee05b809b021a175c03e803b0c02004c05a861911864afc01e85a90b2616e201ec0830042004c04d80b500fa02dc01d86010bae1864462858d016217dc1f99343007a054c04084031939020e01d80b1016e180401e80210026026c05a807d016e00ec30085d70c32230c95f8411016223041dd87a7118a163448387a3083605e42fb8019036230a404180dd031a03ec0b884e301560e84040833f200502de058803b0a561874460890701d202dc03e841b29b60082074c0b10322395c03e40b180fa05e401d80b10c02175c0ac8618816301f420d81790042536c585407d80fa00ec30084ce80fb01f407480b1020e00ec04d859303a20fcc62d40b1816203a603e810701d203c42c981d081e303a463a84230026026c05a879b0ad607a430892eb2a064d6426d860f0ab903a663a809b036200646908569065a008471f8c27062a3042058c03b05da316a03ecaff018e31d201dc0d302f202c404d810d007601f40e885930026347407a803c80fb175c3d1801304b2230c95f807d002630d206ec08302e60cf40e3403b82f21e8c01d40b18162034c28d8013192e004c04d80b50fba27f2069c01318ed02c6009809b016a01a40bc80e125d635d204dc17701360c84211802129b6052204dc09b0162009406985d706322e02069c09b028a015204dc09b02f20522058c0c70137009456b406980262c3201dc01302a22c92010c013004a00842608c4916a6180401d8bad0bb2026a01dc01300423124300803b004a2d4c2608179187610141cf88f70026037a010c06900421bc2034c02501a6004c5b38c590bfe01a464b85d701622f0404dd531111101a600985ff0136323401280b11782176410280688163004c01d8179061e31da04dc03b004a034c0098c5916ce174c1c188c3119a20b43fe883f08b62f040bc8c7680d3034c0098b6718b231dc18e86b0807700ec034831b184101a6188803a80ab004c0128b668077004c7a78af9161a22c4010c36b1221004e010801f004a00ec009821d16a9008600f80210076048a010c055004201540348013007602c40128b77062e2b7a009c03b00263132010c0690041015601d81130076004c02a801918990156079803b807606c402a80130c224dbc01d809b08fa222204dc0dd013603a407885d700aa4ae446687fd05560c7c5d88003175103c601d80b101d201a402a8bbe81d3037402a80f0813703a4009803b0362015418680b1013601a41a280dd111220b4461846303b903760098055176500ee02a80130c2200ec02cc02526dd00ee06e8059004a008408f803b00d2115a01dc02500aa1474ab1803a80b3037402a811f02d22d942028bbf00b2059c09b416980261f3c1b480690605047e00981488137004c181405580aa026c08dc21d01c70c6406a40c982d2317204dc0c90236164c2c5809b019217fc02a80e30bae11ec12c811f11864afc2da81f70006092a08dc0c901c6043408d8c2c81c7032406ec7a302ed032602a83b1018e026e074805480cf0c64616405580aa164c03380250026026c06380a70bfe038c637409b8026026c0a4810d18dd026e0098c75018e019a02ac0250026032404d805501ba029c62e84df184d037606e80130192133a0a4c02516b1037604d8055002631d204dc0670042009400980c70136299c0a980a718e2124c63740a781ba2e7204dc01300ce031c78280c90c32230c95f8c75103231ba033c01300ce02260128ec080cf019c2c980130192019c02a81dd18ea00f461340678026) (q (ReplayFast.packedGroup 6 0x3b6086811a816f07dc1f7878f03ee000c23686f30c1a02dc21d83ef00e61d640d180ed0346068404780050f161e040ed805d01de0f941c282f1026a04ec8f993370a5d03be2388e7304061b7ca4b868081db10ec1c383df07ca0cb4047813528e6080a039c0730796165407780a7863e029a039c1fb0b2a03b4195818108da01cc59480e881df16540c0801281db16540c080ed01de05d40b240ed83fa1e2c2cc81fb08da07fc17782f1030216549fc860d0eb2164c07684eb01d103b6074824104c24c4c2c785c50a7a3c8c013808f01d907fe0fd859508da0cac039818103fa03a4121823082cb006412e816481df006411680ee83fb0fbc0fdc59503ef060403441f583ea42f4088903483eb04a47e241f38b36189431094a483cb10242e740e18b2a0794172842d0fda031407081d10e92317428a86e908fe031a0f3c51718b9079620d87e126122d5a0f1c1e901ff4ec407f8afe83bf06dc89a40bf80d602fa0b7c7db000902ee0b784b9017604d2054c00f002e02a2089c11318b9069662e83312331067e33b937c833311fc62e416180224cfc115848911f5057e0af816119e1062e16a82d923d1044e0899019202e12749144177876a3dea05ac0b518b9059e18280828047182c3ec8328802b4f6c32386452642005400b8022825b11840bb81bb07710496870908f0a0243a2087c39b1a7103fe1078ae881e7164423a40ef82ca0062071c2ad05ed02f605e840081231f84042d38d086611341f380ad00220f44042809101c614b43be859b0b0210bc23940e3886611341f380ad07a200443be859b0b0204fc025842f28a102460228512810b02b41e88433089a0f9c8308011010a17a42968329078a17c40be81571401021621990610dbe031405683d101c611341f38783261600442ca87910b3606a40d28c5d024a0be4096808501de1ab4048817f033d03be36f837f01aa443488d84a1223d038e219878326160ea206cc6d1031503360dc8fd6802300441dd948a80230eec00840bf876602a2008c01101fe3524023c0a7062a020a008c0ad086e0d0440f93a907ca10741c2838704be0bc41ff80cd017e1f84008804701b2038c07780f3062a043a079c3a122be437411a815f175503be18a814c81c70c5413440d981de03ca008c011033208dc09a40cd8fc2033206ac0d52156336a06ac6cf0d9a3282066c43727520f941c2825f083a0d040b380e301d6036406680d482cf4ea420e86df02ce207c21b83e5070a0bc412f83ff0f1607760ee828f053a47ea0eed2430526476a079c0e301d603d406c8db901e5066e0df81b921b104de7ed81b31fd5048e827870320a1044e91592350932406a016c27900590436086811302460a6c09b40dd821a03740918e1f022503362f280cd033502463568090839b1b0427841cb800a007a0e4c1c90dda2eb20e4c20f0dda30ea0e3cbb7041e31b20a3c563028d06be13793cb171106ae89881ab1ff106b64108170835706d4873419fa29e452424a914082ff05fc640419b8d9a0d3a048c5210121065e37486ed1a5d064e2db90b081ef4f6c95d869f01a103a6074831f062a03da0c8c749018d05160a2830502990636185830501d5062601e801882fb18ec6d44179a246399c924417788c205dc0d58fdc82ef070c86790ca82af4c6427a40a381461b440ab417388ee30ac3678c8282e338cc71b8d9b036a398a0b6c041007e49c20b5c44502d63fe40e08fd682d7070c0e290e681d303a418c80ea80d301a4009416984d60e4438587112541025604a80a104e50016002816c818b00140624167800a2a3a0b2c005122505660028a1482a300145b1414d800a2dfa0a4c00519c905160028b82826f00146ad412b800a3222091c0051ad504860028222823f0014632411b800a2e6a089c0051ae5043e0028cf4821b00146a140fb800a33fa07bc0051a1103d60028b7281e7001465f40f1800a32ca075c005194d03a60028cd081c7001466e40dd800a2fc206cc005179d03560028cd881a72c345e0821318ed032663a820f177d031e30187c1121a243c3fb87f9025615da05bc767165502d628a82c681371f5404d80b18876330a053c0051835026e138950a8133195416b82d920d902263398728810f17b446a4083800a30c2040c00501d501f60028bbc80d300140cd40598da231b202ac4e1255d012623b8c6c807b0014700403ba7b61a640b24025800a3252010c00518a9007e0028c92803700146224019800a2c22009cc73000b001408d8013004a001400c821116ce008401d8433003e07bc00d887511f2241c01e85a300920f449d483e500d21d845934049800a009400c81ef003618440c9403d803207bc01280050092007a010c005003208440128b5300421764240403b804a001400c81ef090500860098025000a3e2400c401f803200940f7801f000a18449b794dd0a9d007e00c8025000a08440f7861126de153c01d8b5280330064012801f0042001401e801317821e8c02a85a309f623e4483805900d353b47bf4059800a006c219861107761d8499d83e5070a097c0c94055800a0126064801a807b001459d87a30826004c5e086010bc622c200fc025003e00842018179000a3bf401e821b062a2bda01ec00502f20362010cc27021e006200fc025003e05e400280210436021a010c18916a5) (ReplayFast.packedGroup 6 0x22437781310f220184156829500a203a2030c10701321e2c89b8246806f00dc004852d00be028415a80c50f161a542ca8127011601a437b92e50d820182034c05f0d2a1acc093809b28c21bec3608003011601860f9817880bf1a5435a8fa523be1de411b40418b2a188431291cb003a053c9624037801200dc099869501121bbc0988107008209e415a80990f16091a028c01102360e92020c0090d2a1ad4971800303ae02fa01bc06b0d2a0ab414a82730d6a004497182cf03f5002600486ef0262017c01b80510082430412d90b880831bbc03481d700d604cc0208fa100c2420c941871323f5018612d87c320f61a948f440418262075c04a86ef00d201ac099810705c602748419243050611040e08323223e47ec0209473278601842ca852e813b0b8c09881d7012a01ac3778133020e096c143907b247211040e08323222a47a4947804128e618a4030852e80d3487c12d921880c314b40308af1020601a421a83c304a10256062852d02a101860f193a901ed01460998131028900de00486ef03ae017c0998131020e1a84061806103ba025401b90b720f2478c33082d500a212eca429272806f030c350806103ba01ac37781330262041c32f825b217241ec8f4818b247200dc057956900a21104420884309760c8c40a9333018a0b7406781c1200a362c0f79115013a0d842c286e2812b03d431492a480c30aa4a5940098dde04cc098810700121a8402f80f100c243048aa8143036203ac05081e1012a18a45e5823b05ba0d840904143826243040999083020e030c07a91fb04863ca40dd911f05e6490a030c25b00c103c60988133216e41e48a180f10186478c79482d5221a2d4417981bb245d03c608381b10142078404a8bcb01e248ba030c1072172452c03081b10142078404a8bcb247203c616e836108820482030d07b018647a40c5829316a2302c0dd82a92471017e8ca91b104b6467a004c13302620514083805f0012018412d90b920f64864057868901e10186083908321824a0c90f80af0d2623f4141827904f6490c8fd834b07fd017e02f825b00c2430202fd0b900be4862004c107028a052484190c1243e455488f8037015e0b8c1138143103a00220a4c25b217241ec88a921922961f0c01b80af044e050c10f4145820e42dc83c9251242a499c057869301e30a1c47e40eb826602840f080eb2776063407494f302920c5407840eba10647ec0ee82d501d503d612591fb20820a4412780f5018a0aec0a2814d04c60b5412684e12105093e9529041236207143c79242849b410493395a52506211c10d8150849747ec099908305aa020a124d275252256948284217842e40e2070c0e124c9091e91391bd2192422c90382e308820c8c9394099a41a48e491791db216a02649734245876643d2121c0c50a5a2b5a120c24124b9085e10b925e84830ac493c423f8c5208da11cd151235206e481b423790aa02c457842358e1e05860b08731100a40920b0d251149640ba0adc15b0e620582119cc2f04620c548268c1884630c24638422f98e2083c5dd4059838e1b445d5820f00b108b67f88b171fed0896116822514962c5c80e422da456406c597923c84574bac36f4225a02e04dc9164223ab4a4a2210ed14f1496450210dd155037246c210bd5a5149649ea10ac79106b5084e95d8bc90a964b0a090d40b106e0482108c2110e6220148154211a066292c92c420d962e2cbc81d420ba526292c8204207962e2cbc81b42059ffe4664ad291a48407413c94795a524e5016602c8c26817b02f42e741ab83324a3a06cc0d9175503360d580cd037e06cc7f340cd819a435a0afc15f175508069578449027d0406080820123261cc48ce4201962e039c8c741ffab4a40820fed1832302096c8c341fb8102004a0edd23d2456096c91a41afa6ca1e4a080d19b2322096c8d340e1a07e5694940402396a2008c18d8ad680470544062802316ce2d440708b3b0202076c5b24101a9de21d45ab88f90022241c3788b5281df2d9c065c1510a76032c0d787d50efa02b2065c60b0faa0314194800303a21f5408080cb01dd07de0cc91a483c70f8ca2141db9c4e00145a781db1a622d3c3ed80ad03b70c7c5b7831516f5043e039810f19820e5465c410fa796043a0ead2e328a1074e814873120610686931927f2b4a40f205cc0b90341072e15f82c10ef6527c0d1c1a31fe23fdc12d8ff2835f1f5405841a38346464cad2919c834704e4597918e8343135c25c419b8b3208e20c4c00b28a1060698683a7027905de2cd947482530ecc79f820c823300040ea81190252045484a41199fda04647e1412b9b12019a077c0ef033242ea033c17700ce31bc826812a82ef30b418a8c1682eb1a7c7a1416581ce096c9304161a42e09ec8f3415ba42609ec8f04159895631720a3c4ad18b904ee28a8c5c826f129c62e411b8fae0582086c32702ed03ee0cd813681ef056c12e40ef800603da076c1b103c503960e9814681bb193407240b7a3fa0012053c3a3073e0e6465b407384de06bc5b740218bda42bc02088e2800716540c480730302001405b80030b324dbc2c980dc800707dc0108003014d00860c08073016e072c2cc8013004205640a884b100f902de0e58073030202dc2c98599000a03b40778021021a0c6407d410d853604aa077c3190299)))) (q (q (ReplayFast.packedGroup 6 0x5694941409d8236050c0018473010a00dc03c8009210a49b416c8a48810b050c34b80110286000c239809302de00dc04292a6806f050c0018473013a05bc34b809300221c2401b40938286024a04ec09d0e1a002408d80130191027604e811b0069027608d806b8e124aaa00ec0352549000e00192e30236007401a863b00d64a9c952810900220216064928902621404861406b8e12000c971811b003a00d431d92ab0212004401bd27504b64a4201ac70d0e0e4a9a00ec11b0cda19bc359823b006a0074001814300f219b408d866f047600d405186e925c6205c0c68219039a020c0c281b0806b046c00192e300f200d40428817031a08640e68083030a037c0d840358cda046c35980790ce619c40a1920724e6422c16a8037063e340c682401d8286012418f80d480070074090823700f205143e583e30d1e1de401a81690286073c00180f706be1df4041806b089221e4096406b80be069200ec11b021e2bc400e80f9028608dc00b843b028a1e7431f8079026a34941fa83e707f601ac2bf8540803b15c403c809f01762bc43ce863d0c7e050c08d823f010a01bc3be80f70ef20d7c04180e3025e171425c809d003a035c0c180b8825f18fc3ce8079013e15c411f877d15e203dc1af80830ef201bc08d8085017607cc0bc80b9825e07f40ef80b921c904be041814300ce071c11a8d890495038e07b808300de01e40a18135025a0b9c0f940bb828a1e7403c814308ea003400588d1013e02ec08785ce8177050c23a800f0c7e000c2a0401380f2004a008c079002102e6870825b21bd02760ab810f001a002c25c809f04ad023e09880e280f3055c087807901721914047806f27b5023e03c813304aa046c0a180bb011e01a404e40c9845e4a2492c8b2f20650276099814300f202ec08d82550405023e08d825502661e143d7825d040501e612c809d04a6097c12a8133023601bc07b80190f221de43c29001010602b43d780c10c7e191c326853f01621ad437b808f049202b412a8133032e01e404a81992475023e12a812f02860bdc0648261011d097e037825304aa04cc800811b0409094e037825284bb050c0b9425384a6046c04e82550266080c099825500d31c34034425384b24f6c9908647002e00642a040b183fe02c4a30422f84a6096c09c902a813b02740a186de813b09640a1816f045e0274056841d05d108be0a181330cda03dc3c880830182072632686dc8183006403785c90b8e07cc475812c813b050c0b782590b921b7c04e9503181a1eb40a5936500de150204ec6c702861a5c7af931f026609540d182550182050c07b806f0032020c1178067046a071c2ed8d89158212bc79b8f330139017e041814300ce08d40e381c900bd096612b80290d8e095c01483e90286046c980817284ab050ca3592af009618f40a480b902ae156c12a825780a6173a12ac1e91ebe09d2129d0472b4a49b20d8d3b90362470415080a91962456c0d991248193019c0e380c9046a3624366925084a345143989152846b0664117423182764a040cc8230835b06b40624217846a085c3838050849f07047e9416582ca093c58b8731250d093e92a80e724d1035e00e80d70041091e1239118849b3f8c7f08b171fc90836821820d204d059694b816524f9092e89e81b3220d05be0b786de848f444412d910882174b64085813c81ff03fc17540d381a6066494840d38dd2034a121c10503da4b5207ac44101ea362466683151a09017e6c49252800b017c00242418486001211fc23f000908de11b800484774294002423384660012114d13900090106020800482ef05dc0024021804200120f9c1f30009089e981800484472e7c002421fa09a0012079c0f3000902460488004810b0214002419383260012043c0870009026e04d8004816302c40024219a51a0012068c0d1000908462f8800483ff215400241fb9986001201ac035000907be167800483cf0ce400241e5a37600120f0c375000907768548004839f184c00241cd8fda00120c6d4a90009062e6a4800482f342bc002416989a200120b3c60900090586311800482af188400241518b2200120a7c59d000905362cb80048293179c00241458c1600120a1c52d000904863ea8004823f18ac002411b8c520012087c6250009041e2f68004820b17a400240f78b42001207acccf062a341a078c69723ad02ee35e80ba81d7001435085e90452073402e40e98dd203ba041c0230a75020600285e90d2a43cc30f86fa80fb00142f4869502ad01d63f0800480e701cc03a903d162e411203acb2f14964a62039d26b205204dc931406f8b2a0012030c0e90169011ea198004807b08640824025a27e451c12d914e803f0184039401b83ce239458140198b360012009c69f00234c7c0378074800b02040098047003600f400c801107a253a404180eb00fa001400f811f29de0092075c1fb003610cc1a0878f039d006e0b3801a81d31e2c05e40af9e12011602280ae819f033c7fa40e18f223fac7ff81bb2041033e0dd901a809b0adc15f804d2a19030e9718168817b084407040af809604fa053c1c5038206ec81991170bde4532050cdcf28b10276218888c813348ec0ff9232812b1104102406b817a0792034d26d0446411a030c0a7021d01460b08240806f32846c48ca28013002401b81330d2a) (q (ReplayFast.packedGroup 6 0x62c02280ff00de076402681f680af44ac89780e72259011600c8201020a0844022947500ae02bc06140438032527c0c5806f01ee07b40f481eb1456016c0d4804300ca03fc0018045004e01b40b88082808701bc07b805b0352170c2dd804d0316010c02e80710f16047a038c05b01ee28ac0f48019293e062c03780650f8e0ae4223406583520fa41fb83551cc638dc74782771d2d01760f4800303b203fc73184b31d41010e00c949f01ee07a40c587790eee017403287eb057a010a02ec7770ee21de403780f700b606a451585c30b76062c00c800b28a216f4065811f03d2000c07f936b00d2398c71b8eb308d63a4a02dc1eb03d20fc41fb8019293e062c03780f700b60ecc8e581a71e121fac03b82bd070a111c3bb8ebc80b703dc0f583f107ee07b40c5801923de0e1c3bc877700b6009c025809e80b707a4a4f806d04ca1fac021c4471d7900b6128914c8057000c298401180de01c40ba800d0a8e0044009c78f0025004600c8071001a016c008804b03a9004600685470022010c00c805d00e203dc03a805b293e012497292e3005603ac0168ad906422dba03ace5700ea064c024810501b501c607b800d0a8e01c41358000805704ec0154049818a006c015c02b009101c600683b302ed0176a4f80e5071a107c086405b83de010e03780f7035100460068547003204fc02594510c7e23ac9578043027a014c038827509b205140b0815d0021010e2c48f430c76015a006c08503ae4fa4044803f003202fc2c4800d23e601040548cb127d2010c01f81010042016a006c00d0122141202dc44700b60fe4ab783e080b70174028837b00b6056c58b80e723b9017622081c1051e2d0c0f8805c808301041234089a73e021643080b480d7093410e8b2f026e44fa034c0ed1d2d004e035801300d22014823406ba5364a0409c903e80d3039c009405180a2076a02ed075162e41ba02dc29302b501460288731162e48da02bc003008a5142028d22d01ce48a2024d01b049e3fd2015c02b22060714871402b837e070c8c240018092000401580510032217c0828f09009616fc08f878b009300ac0008049205e40dc07390408093012409b880525050126949813924f100ae000811b000601bc0d581d08013014c0878157292e013c2b184e109a6137412b863f0012052c0a685408013013c0a588e31e45000603c8001001200ac820811b024601bc5e4402b90c22cbc8d880030056044408e90c1275e420a015cb2f043603dc120400980f20004103820a80030124000806b00ae4fe4042805d243e0a149fc921f011601a4430868f22aa02cc1b9805b1096213c9948823001215ac0b3857d02a2558426c949f223e420c8fd94170056196431d823d263e0ccc14640098d1e02cc9fc921f10c2455402d885127da022c004929300be0e9c2b190c1223e0454439405d80ba0216000926700f301bc8004049800201e493390012876012203cc20901e6002c98f863b02a211ca035cf871e8a19c40464049829a0124062405d8ce24004991800b02a25142000c00100af4094026c06f00d5000609b804d0002015c104808b0012017c2b1911b036a21848a84057800204dc045858900ae002411c4057a92e0332000c13701160174004806900d615ac0a885870b12527c059915100023eb49fc80570cc20a6490e837300b6212c4279329104608f4ab081950666446c0a082da80d7006402fd32100be4f6a034c14d029e0d4c990805f8c76062202ec0c5029e066a004c10f02ae134c00482570afa016699093db002e3b4a026c13724ba046c9394049a28646540dc9024808301040738b17220d01068898731221500de1f883e9089603b201ac1a103a6292c4029256803b01bc0018181003900a634a866d283e026c98c401d800608c2008c00325c60044338821680234b8c0084013a51204dc8194011803a00d403540098292055c2ad82568007006407b80370022001403c8143000607a40838179039e08a46bc88d1001204c4156802103c6052c0f382568013004403c822902f200dc002813500121e44026400984420bc40f78102800701e400981851b9e02dc04f80110006024c0a18473005205cc0044029806e0044093814300f204d4173811b0ef201bc02c81f28027020c01b8011000a087c0018093028611cc0098029079602dc020816b0236012406c8095041e4632020c03700221a540448214805300440418037028601e40148041026a0b9c038809f021e055c08d87910ef2095c060805981624b92020c011006e0014093814300f2025c04f8040805300dc0088005043e1a540018093028611cc03c80290012022402c854d02be046c87740298f2204b2008c06902861a5c001808500ba1af401b80f1043e1b1c014837102de11cc03c822b0022043c0ab877901ee01bc3c8808304ae07cc06088eb02620224047821500be049400381df02c6460c2ba9126810b050c0e440698236050c0018473006e01e40348707211a470493a879105b21314056924b08823412034c0690286000c239808504064a3c098887a810b01a40a1800308e600dc03c928b24de421c8db95a5209204c43c890c5015a491407a82ad05664884389920080d300dc03c848f288a04d201bc037010a01a408d8013003901a604280370286000c239811b003a0274034904124ce) (ReplayFast.packedGroup 6 0x6e002806f01ee07a407f8023077606a47194009800a1e3c3c880f7019228ac0044011800a03dc00c80ab0796010a003c011000a1df400380030f1e01bc02b81d08023001403780f703520eec001806f03b200143c781f6800b0044015811b000a007c0d2802b003601bc0088005003e00cc01784d70042062c00181d9023603dc00c877b261a218499083a72576373c1c48007025a00c402540339d523a7412d8b2f1d424c346cd402f803e001400d802b02ae046c082801100de006412b805903490086017801b0056046ca8081e9003e0014001801100de03dc00c802109ae073c20f803b0086068a017c01b0056046ca80801f000a00440378019010e00ec0d240218056055c00d810504ae0014029811b00de006401a401f8056000c0c5806f03b20664017801f0dca006407b806f0316006c0158029000a000c0ec811b0a12004407787b90c0e040c0108ae315ca10a40cc8dd70a6e03240c880c7121a02ac57087450fee09fc285402181ee062c1908b58803f062c037802b000607640cc801901ee01bc0c5801b005600a4002811b0022007c010802f8056000c08d801901ee01bc0c5801b0052029c91d402181ee03a200fc021003d00a60ab8003020a4c849ed80ff002e002c32381e911c6150426b825680434a145979252803f4a449869050800b0014015818b001f000c1814005800a01bc015800301ee003c1d680dd0352007c0268020803f0ab407e82f6801f1de4002806f00564004001811b002203dc007801f040a02ac08b8032803f003c015801b01ee01bc0c587792002001402280d10006046c0828019003d0086002806f0056400408d801101ee00ba00fc1d9076623b4069400f8056006c07b806f03161de48008005008a00dc01484b501a2000c0ec811b020a004400c800f00b6034c0e7802111c605ec1f281550132018c00f400f805603dc001800f002e0294024804d80de00ac800811b0022038404c81c504090126015800f01ee000c00b80a5000a01bc800811b002200ba01bc00500de00ac80080530236000c00880f7003217142e488eb0a8207cc0078017014a00da022c779000a01bc00d802b2002014c08d80030022062c07b801909ae00a42e488eb0a8207cc00b8caf006f04b4017c0ef0dd20922014c05302ae000c082825704860fc40f583fb00ba4b4c17e81a6800b01bc00d802b20021de40ab8003020a00440c580f70d2a00a400286f7096a13cc017825703d204a402e402f80360414008802b00521a5400286f7096a13cc972806f0316000c02980f700321724475854103e6005c657802e800b006c0158029000a1acc34a877902ae046c082801100de03dc00c87b9013607ec05880ef0df60fc425a954309e603042a0801700f500b603780f7048900ae008802b005a03dc01b80ab00361de43c586b3008a01f4156818b01fa0bdc1814045813602040ff4043851a516201bc02b0f16062c00e402d80de00ac800878b002202f2015c011005602d4430806b006e01bc008802b01ee01ac05a877b044a4aec0398389212100ae07b806f00224c34028802b004a00b4456804c805700ac016c0f7010500ae008806f261a01440dd81008037004403780f7018a006c024802d0056043c022930d006f08940de81bb045a033a015c01b00de4c3401581570236000c0298049005a006c07b80c5031601bc00c801500d200dc0de8d9a8057006c03792bb00860124016806f00361dec07b80c5002200640158225037a0e240bf88e50256408a024c86100350116037801b19aa4b6407b8019020e043c6e7810b009100b6037802d2002006a021c079003500b600d80f7018a00440378019005601ac001811b02ae043c029802d002900d60f9814b0e3606ba016c0371cc500ae00d806f2619006e00880430056006c022878b0059006e022801100561e2c05e804501ee031401a878b0056010c0c58019003a028400d819c806b01143c587790f0a00ac02180f7018a004403780190f5a08cc03380351b1205fc641838902aa02f44ff82d328fa314201ac0450f1600ac00c80f7018a01bc11980670f0a1eb43bc8043002200d40bf8c830bba013a01ac0110ef201bc119806102a6006403385370d56176c2a888a7111600d403f88e5028d01860308575245206dc8834061a46206dc887404f8a6e1aac1c48155009e1544453888b006a0b4c0234035822600d40de857502b1013e0a98046808b00ac0088101002200ac028804301ee03140dd802582760092021c02b01ee01bc02180450489013602081c102010116021806f087e00440c5804d008a0142026c011031601340228100809b03dc06280110316070402080458f160072021c0610023010c026818b00de03dc00c80110006046c02a800903b205e407f8039009e01143bc805b800e015e2129134809f0314224812c808b0044029810f02ae046c021806f0032134c2e78045001e150438d87170f25011600880530086055c08784d30b9e006407b806f007200240c5800328a218fc2a08017014a00be096802e8073014c08781570766514423a863f09a600e2008c0190022041c10880451e125144a3a80c2809703bc3a48ae0808b012c0278178802303dc0c5804501fe01bc0ec804d0032016c3c5877700ae0ecc00890f50395015e00380570aea04ec8cd405b81ee))) (q (ReplayFast.packedGroup 4 0x8c062822327b603fc0ee817c801700143c887890002002c106800f00d601bc00c8013078e0eec0f081d1031e019c63387251895004e00287910002003c035806f016a1dec9908003000a1df403780f70032076407f8013076a11641468046802700f424b400b80de00040028791016a000c07b800f00d606e41d380230ef61df403981d1001607d40258ae3077e084c56c830715b9003e00080050f220212005c00500021e3c09b8b2f24c9002600080050f22004a003c165067e0102001c001000a1e3c3c8806f0032000c8d791b5162e04dc8cc81f91ffd000e00080050f1e1e448d791b501ce4692000c0050f1e1e440378007261a2f2400a800100060d648e04003800e01bc990801901ee002c00b810f02ae014c002930d00120164001825709ae238c6e788610f1e00a407d802280070064003806f2642002c9ed863b28a203dc002930d00061e440f4800e802b006407b806f02ae043c0298007000a4c34004932100164f6c31d9451002e0164001879109ca13544718257001f373c00d803280134c84005801503da07a40f581ad1b9e009a003c003000a03dc0038009015600441e880ff02f2011c65783e307ce34940074009800e002400f801900aa03dc002800300de05e400d803901fe008c3c780fa803f00143c787910191) (q (ReplayFast.packedGroup 2 0x2ac01683cb055e003c0c980c5261a089c01f8ad723b204640038b54801b03dc041800d000a1e3c00e400d8016000c00080050f2201bc07b8019078e0f44054800d02da061c0f2400d801a0614007d30d004a06cc020400b800200143c8806f016a060400080050f2202d43c7800303261e2403780f70016) (ReplayFast.packedGroup 1 0x1000601bc00c805f001100060018001000a1e4400c819f26fa112408282110185000e0018001000a1e3c3c4879100de03dc005800d0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36601 : (runProg 6 (evenMask 217) (s36601,get4 s36601 0) p36601).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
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
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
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
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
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
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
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
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h24 h39 h56 h64 h79 h80 h86 h100 h103 h108 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36601 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3352,Z6793,(R u1 Z3 1)⟩,⟨Z696,Z4260,Z7557,Z696⟩,⟨(R u93 Z1499 93),Z5172,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2385 45),Z6102,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z158,Z3641,(R Z7015 u64 64),Z158⟩,⟨Z993,Z4530,(R Z7775 u64 64),Z993⟩,⟨(R u39 Z1771 39),(R (R Z5279 u15 15) u79 79),(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨Z2574,Z6278,Z2574,Z2574⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3877,Z7239,(R (R Z350 u79 79) u103 103)⟩,⟨(R u24 Z1203 24),(R (R (R Z4774 u15 15) u79 79) u100 100),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u39 Z1996 39),(R Z5452 u86 86),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2839 u103 103),Z6430,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z506,(R (R Z4124 u15 15) u79 79),(R Z7434 u80 80),Z506⟩,⟨Z1406,(R Z4964 u86 86),Z1406,Z1406⟩,⟨(R u108 Z2219 108),Z5886,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u124 (R u108 Z3090 108) 124),Z6624,(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3422,(R Z6838 u64 64),(R u65 Z30 65)⟩,⟨(R Z798 u15 15),(R Z4326 u86 86),Z7623,(R Z798 u15 15)⟩,⟨(R u93 Z1533 93),(R (R (R Z5208 u15 15) u79 79) u86 86),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u108 Z2466 108),Z6140,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z184,Z3707,(R Z7080 u80 80),Z184⟩,⟨Z1009,(R Z4584 u100 100),Z7833,Z1009⟩,⟨Z1830,(R Z5318 u86 86),Z1830,Z1830⟩,⟨(R u113 Z2614 113),(R Z6314 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z366,Z3986,Z7285,Z366⟩,⟨(R u56 (R u24 Z1221 24) 56),(R Z4804 u86 86),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨(R u56 Z2042 56),(R Z5501 u86 86),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2946,Z6512,Z2946,Z2946⟩⟩,⟨⟨Z554,Z4155,(R Z7458 u80 80),Z554⟩,⟨Z1427,Z5022,Z1427,Z1427⟩,⟨(R u124 (R u108 Z2287 108) 124),Z5978,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6681,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3491,Z6869,(R u65 Z63 65)⟩,⟨Z923,Z4378,(R Z7711 u64 64),Z923⟩,⟨(R u24 Z1623 24),(R (R Z5228 u15 15) u79 79),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2509 113),Z6184,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z247,Z3758,Z7158,Z247⟩,⟨(R Z1041 u88 88),Z4656,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1940,Z5352,Z1940,Z1940⟩,⟨(R u113 Z2719 113),Z6350,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z406,Z4043,Z7356,Z406⟩,⟨Z1328,Z4908,Z1328,Z1328⟩,⟨Z2133,Z5602,Z2133,Z2133⟩,⟨Z2991,Z6548,Z2991,Z2991⟩⟩,⟨⟨Z577,(R (R (R Z4195 u15 15) u79 79) u86 86),(R (R Z7485 u64 64) u80 80),Z577⟩,⟨(R u124 Z1449 124),(R (R Z5072 u15 15) u79 79),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2320 109),Z6018,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3237,Z6714,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3585,(R Z6938 u80 80),(R u1 Z101 1)⟩,⟨Z968,Z4448,Z7745,Z968⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5251 u15 15) u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2526 49),(R Z6232 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z288,Z3823,(R Z7193 u80 80),Z288⟩,⟨(R u24 Z1153 24),Z4739,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1963,(R Z5419 u86 86),Z1963,Z1963⟩,⟨(R Z2785 u86 86),Z6390,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z472,(R Z4083 u100 100),(R Z7401 u80 80),Z472⟩,⟨Z1360,(R (R Z4931 u15 15) u79 79),Z1360,Z1360⟩,⟨(R u108 Z2176 108),(R Z5712 u100 100),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 Z3035 124),Z6586,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4226 u15 15) u79 79),Z7525,(R u108 Z611 108)⟩,⟨(R u29 Z1483 29),Z5109,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2337 45),Z6060,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3309 124),Z6769,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3359,Z6801,(R u1 Z18 1)⟩,⟨(R Z721 u80 80),Z4288,(R Z7563 u64 64),(R Z721 u80 80)⟩,⟨(R u29 Z1503 29),Z5192,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2409 109),(R Z6110 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z162,Z3651,Z7029,Z162⟩,⟨Z997,Z4547,(R Z7786 u64 64),Z997⟩,⟨Z1789,(R (R Z5293 u15 15) u79 79),Z1789,Z1789⟩,⟨(R u49 Z2579 49),Z6288,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z354,Z3881,Z7249,Z354⟩,⟨(R u24 Z1207 24),(R (R Z4779 u15 15) u79 79),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2030,(R Z5459 u86 86),Z2030,Z2030⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6438,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z510,(R Z4132 u86 86),(R Z7439 u80 80),Z510⟩,⟨Z1410,Z4980,Z1410,Z1410⟩,⟨(R u108 Z2224 108),Z5942,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z6658,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩,⟨⟨⟨Z35,Z3434,Z6846,Z35⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4332 u86 86) u100 100),Z7688,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1557 29),(R (R (R (R Z5212 u15 15) u79 79) u86 86) u100 100),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u108 Z2478 108),Z6154,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R Z191 u100 100),Z3716,Z7086,(R Z191 u100 100)⟩,⟨Z1023,Z4598,Z7844,Z1023⟩,⟨(R Z1840 u44 44),(R Z5325 u86 86),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2626,(R Z6326 u80 80),Z2626,Z2626⟩⟩,⟨⟨Z371,Z3994,(R Z7297 u80 80),Z371⟩,⟨(R u93 Z1286 93),(R Z4816 u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2048,Z5525,Z2048,Z2048⟩,⟨(R Z2970 u60 60),Z6522,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z561 u79 79),Z4167,(R Z7463 u80 80),(R Z561 u79 79)⟩,⟨(R Z1437 u60 60),(R (R Z5057 u15 15) u79 79),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2299 45),Z5990,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3182 u64 64),(R Z6686 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3498,Z6874,(R u65 Z67 65)⟩,⟨(R Z930 u86 86),Z4388,(R Z7726 u64 64),(R Z930 u86 86)⟩,⟨(R Z1654 u88 88),(R (R Z5234 u15 15) u79 79),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2513 113),Z6196,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z262,Z3762,(R Z7166 u64 64),Z262⟩,⟨(R u93 Z1082 93),Z4672,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1946,Z5361,Z1946,Z1946⟩,⟨(R u56 Z2736 56),Z6362,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4054 u15 15) u79 79),Z7364,(R u65 Z440 65)⟩,⟨Z1343,Z4914,Z1343,Z1343⟩,⟨Z2146,(R Z5612 u100 100),Z2146,Z2146⟩,⟨Z3018,Z6556,Z3018,Z3018⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4200 u15 15) u79 79),Z7490,(R Z588 u44 44)⟩,⟨Z1453,(R Z5078 u100 100),Z1453,Z1453⟩,⟨(R u109 Z2324 109),(R Z6026 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3260,(R Z6749 u80 80),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3596,(R Z6944 u80 80),(R u65 Z115 65)⟩,⟨Z972,Z4462,Z7756,Z972⟩,⟨Z1734,(R (R Z5257 u15 15) u79 79),Z1734,Z1734⟩,⟨(R u49 Z2531 49),Z6244,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z296 u86 86),Z3847,(R Z7198 u80 80),(R Z296 u86 86)⟩,⟨Z1160,(R (R Z4751 u15 15) u79 79),Z1160,Z1160⟩,⟨Z1969,(R Z5430 u86 86),Z1969,Z1969⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z6398 u64 64),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z483,Z4088,(R Z7406 u80 80),Z483⟩,⟨Z1368,Z4938,Z1368,Z1368⟩,⟨Z2187,Z5732,Z2187,Z2187⟩,⟨Z3044,Z6596,Z3044,Z3044⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4232 u15 15) u79 79),Z7534,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1487 93),Z5129,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2357 109),Z6068,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3319,Z6777,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3372,Z6812,(R u65 Z22 65)⟩,⟨Z790,Z4306,Z7588,Z790⟩,⟨(R u29 Z1507 29),(R (R Z5197 u15 15) u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2435,Z6120,Z2435,Z2435⟩⟩,⟨⟨Z166,Z3674,Z7039,Z166⟩,⟨(R u24 Z1001 24),(R Z4556 u100 100),(R Z7793 u64 64),(R u24 Z1001 24)⟩,⟨(R Z1815 u100 100),(R (R Z5302 u15 15) u79 79),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2590 49),(R Z6296 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z358,Z3885,Z7257,Z358⟩,⟨(R u56 (R u24 Z1211 24) 56),Z4785,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R u39 Z2034 39),(R Z5474 u86 86),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u56 (R u24 Z2859 24) 56),(R Z6448 u64 64),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z528,Z4143,(R Z7445 u80 80),Z528⟩,⟨Z1414,(R Z4992 u100 100),Z1414,Z1414⟩,⟨(R u108 Z2269 108),Z5960,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z6666,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3455,Z6854,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4346 u86 86),Z7695,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1580 93),(R (R (R Z5217 u15 15) u79 79) u86 86),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2493 49),(R Z6168 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3722,Z7092,(R u1 Z201 1)⟩,⟨Z1030,Z4604,Z1030,Z1030⟩,⟨(R u45 Z1880 45),Z5331,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u124 Z2663 124),(R Z6336 u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z386,Z4006,(R Z7302 u80 80),Z386⟩,⟨Z1304,Z4850,Z1304,Z1304⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),(R Z5550 u100 100),(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,⟨Z2978,(R Z6532 u64 64),Z2978,Z2978⟩⟩,⟨⟨Z565,Z4183,(R Z7474 u80 80),Z565⟩,⟨Z1441,(R (R Z5061 u15 15) u79 79),Z1441,Z1441⟩,⟨(R u45 Z2306 45),Z5998,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3206,Z6694,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3505,(R Z6880 u64 64),(R u65 Z71 65)⟩,⟨(R Z934 u86 86),Z4426,Z7736,(R Z934 u86 86)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5238 u15 15) u79 79),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2517 113),Z6204,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z269,Z3767,Z7178,Z269⟩,⟨(R u24 Z1098 24),Z4703,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1950,Z5368,Z1950,Z1950⟩,⟨(R u56 Z2750 56),Z6369,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z455,(R Z4062 u86 86),Z7372,Z455⟩,⟨Z1350,(R (R (R Z4922 u15 15) u79 79) u86 86),Z1350,Z1350⟩,⟨(R Z2158 u44 44),Z5642,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 Z3026 124),Z6564,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z594,(R (R Z4208 u15 15) u79 79),Z7498,Z594⟩,⟨(R u124 Z1457 124),(R Z5089 u86 86),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2329,Z6036,Z2329,Z2329⟩,⟨Z3293,Z6755,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3618,Z6950,(R u65 Z125 65)⟩,⟨Z984,Z4506,Z7761,Z984⟩,⟨Z1756,(R (R Z5262 u15 15) u79 79),Z1756,Z1756⟩,⟨(R u113 Z2551 113),Z6256,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z300,Z3857,Z7202,Z300⟩,⟨Z1193,(R Z4758 u100 100),Z1193,Z1193⟩,⟨Z1974,(R Z5436 u86 86),Z1974,Z1974⟩,⟨(R u39 Z2807 39),Z6410,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z492,Z4099,(R (R Z7410 u64 64) u80 80),Z492⟩,⟨Z1377,(R Z4942 u100 100),Z1377,Z1377⟩,⟨Z2206,Z5742,Z2206,Z2206⟩,⟨(R u124 (R u108 Z3081 108) 124),Z6608,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨Z682,(R (R Z4246 u15 15) u79 79),Z7541,Z682⟩,⟨(R u93 Z1491 93),Z5143,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2361 109),Z6082,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3325,(R Z6783 u80 80),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3378,Z6830,(R u65 Z26 65)⟩,⟨Z794,(R Z4319 u86 86),Z7600,Z794⟩,⟨(R u93 Z1527 93),(R (R Z5202 u15 15) u79 79),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2458 u44 44) u64 64),Z6132,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩⟩,⟨⟨Z175,Z3680,(R Z7073 u80 80),Z175⟩,⟨Z1005,(R Z4567 u100 100),Z7806,Z1005⟩,⟨Z1822,(R Z5313 u86 86),Z1822,Z1822⟩,⟨(R u113 Z2604 113),(R Z6308 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z362,Z3975,Z7266,Z362⟩,⟨(R u56 (R u24 Z1216 24) 56),(R Z4800 u86 86),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u56 (R u39 Z2038 39) 56),(R Z5480 u86 86),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u113 Z2928 113),Z6500,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z541,Z4148,(R (R Z7452 u64 64) u80 80),Z541⟩,⟨Z1419,Z5006,Z1419,Z1419⟩,⟨(R u124 (R u108 Z2278 108) 124),Z5968,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6674,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3471,Z6859,(R u1 Z43 1)⟩,⟨Z905,(R Z4364 u86 86),Z7700,Z905⟩,⟨(R u93 Z1592 93),(R (R Z5223 u15 15) u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2505 49),(R Z6176 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3738,Z7140,(R u65 Z227 65)⟩,⟨(R Z1037 u88 88),Z4650,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1920 u103 103),Z5341,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2682 49),(R Z6343 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z402 u88 88),Z4023,Z7312,(R Z402 u88 88)⟩,⟨Z1321,Z4903,Z1321,Z1321⟩,⟨(R u109 Z2110 109),Z5587,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2985 124),Z6536,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z570,(R (R Z4191 u15 15) u79 79),(R Z7480 u80 80),Z570⟩,⟨Z1445,(R (R Z5066 u15 15) u79 79),Z1445,Z1445⟩,⟨(R u109 Z2316 109),Z6010,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3211,Z6704,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3566,Z6908,(R u1 Z91 1)⟩,⟨Z959,Z4436,(R Z7740 u64 64),Z959⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5246 u15 15) u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2522,Z6218,Z2522,Z2522⟩⟩,⟨⟨Z277,Z3794,(R Z7187 u64 64),Z277⟩,⟨(R u24 Z1111 24),Z4735,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1957,Z5385,Z1957,Z1957⟩,⟨(R Z2781 u120 120),Z6378,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z465,Z4075,(R Z7391 u64 64),Z465⟩,⟨Z1356,(R (R Z4926 u15 15) u79 79),Z1356,Z1356⟩,⟨(R Z2162 u44 44),Z5657,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u124 Z3031 124),Z6572,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u108 Z601 108),(R (R (R Z4215 u15 15) u79 79) u100 100),Z7516,(R u108 Z601 108)⟩,⟨(R u29 Z1471 29),(R Z5096 u86 86),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2333 45),(R Z6044 u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3300,Z6761,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3633,Z6996,(R u65 Z129 65)⟩,⟨Z989,Z4520,Z7771,Z989⟩,⟨(R Z1762 u100 100),(R (R (R Z5268 u15 15) u79 79) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2555 113),Z6264,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z332,Z3873,Z7212,Z332⟩,⟨(R Z1198 u88 88),(R (R Z4770 u15 15) u79 79),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u39 Z1984 39),(R Z5443 u86 86),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R Z2835 u120 120),Z6418,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z499,Z4116,(R Z7417 u80 80),Z499⟩,⟨Z1393,(R Z4954 u86 86),Z1393,Z1393⟩,⟨(R Z2211 u44 44),Z5809,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z6616,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z689,(R (R Z4252 u15 15) u79 79),(R Z7545 u64 64),Z689⟩,⟨(R u93 Z1495 93),(R Z5152 u100 100),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2365 109),Z6094,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3335,(R Z6788 u80 80),Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3353,Z6795,(R u1 Z6 1)⟩,⟨(R Z718 u80 80),Z4262,Z7558,(R Z718 u80 80)⟩,⟨Z1500,Z5176,Z1500,Z1500⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6104,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z159,Z3642,Z7022,Z159⟩,⟨(R u24 Z994 24),Z4531,Z7782,(R u24 Z994 24)⟩,⟨(R u39 Z1772 39),(R (R Z5283 u15 15) u79 79),(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨Z2575,Z6280,Z2575,Z2575⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3878,Z7240,(R (R Z351 u79 79) u103 103)⟩,⟨(R u24 Z1204 24),(R (R Z4775 u15 15) u79 79),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u39 Z1998 39),(R (R Z5454 u86 86) u100 100),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u56 Z2841 56),Z6432,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z507,Z4126,(R Z7435 u80 80),Z507⟩,⟨Z1407,Z4974,Z1407,Z1407⟩,⟨(R u108 Z2220 108),(R Z5894 u80 80),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u124 Z3091 124),(R Z6628 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3427,Z6840,(R u65 Z31 65)⟩,⟨(R Z802 u15 15),(R Z4327 u86 86),Z7624,(R Z802 u15 15)⟩,⟨(R u93 Z1536 93),(R (R (R Z5209 u15 15) u79 79) u86 86),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u108 Z2467 108),Z6146,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z188,Z3708,(R (R Z7081 u64 64) u80 80),Z188⟩,⟨Z1017,(R Z4587 u100 100),Z7835,Z1017⟩,⟨Z1831,(R Z5320 u86 86),Z1831,Z1831⟩,⟨(R u113 Z2615 113),(R Z6316 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u24 Z367 24),(R Z3990 u86 86),(R Z7286 u64 64),(R u24 Z367 24)⟩,⟨(R u24 Z1222 24),(R Z4806 u86 86),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R u56 Z2044 56),(R Z5508 u86 86),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2952,Z6514,Z2952,Z2952⟩⟩,⟨⟨Z558,Z4156,(R Z7459 u80 80),Z558⟩,⟨Z1430,Z5023,Z1430,Z1430⟩,⟨(R u108 (R Z2290 u100 100) 108),Z5980,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨Z3158,Z6682,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3493,Z6871,(R u65 Z64 65)⟩,⟨Z924,Z4380,Z7718,Z924⟩,⟨(R Z1629 u64 64),(R (R Z5229 u15 15) u79 79),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2510 113),Z6190,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z255,Z3759,(R Z7162 u64 64),Z255⟩,⟨(R u29 Z1044 29),Z4668,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1942,(R Z5353 u100 100),Z1942,Z1942⟩,⟨(R u113 Z2726 113),Z6352,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4047,Z7357,(R u1 Z408 1)⟩,⟨Z1329,Z4910,Z1329,Z1329⟩,⟨Z2136,Z5603,Z2136,Z2136⟩,⟨Z2997,Z6550,Z2997,Z2997⟩⟩,⟨⟨Z579,(R (R (R Z4196 u15 15) u79 79) u86 86),(R Z7486 u80 80),Z579⟩,⟨Z1450,(R Z5073 u86 86),Z1450,Z1450⟩,⟨(R u109 Z2321 109),Z6020,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3242,Z6734,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3591,(R Z6940 u80 80),(R u1 Z102 1)⟩,⟨Z969,Z4450,Z7746,Z969⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5252 u15 15) u79 79),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2528 49),(R Z6234 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z291,Z3830,(R Z7194 u80 80),Z291⟩,⟨(R u24 Z1154 24),Z4740,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1965,(R Z5420 u86 86),Z1965,Z1965⟩,⟨(R (R Z2786 u86 86) u120 120),Z6392,(R (R Z2786 u86 86) u120 120),(R (R Z2786 u86 86) u120 120)⟩⟩,⟨⟨Z475,(R Z4084 u100 100),(R Z7402 u80 80),Z475⟩,⟨Z1362,(R (R Z4932 u15 15) u79 79),Z1362,Z1362⟩,⟨(R u108 Z2177 108),Z5718,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3038,Z6588,Z3038,Z3038⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4227 u15 15) u79 79),Z7526,(R Z612 u80 80)⟩,⟨(R u93 Z1484 93),Z5121,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2338 45),Z6062,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3314 u120 120),Z6771,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3366,Z6803,(R u65 Z19 65)⟩,⟨Z722,Z4290,Z7582,Z722⟩,⟨(R u29 Z1504 29),(R (R (R Z5193 u15 15) u79 79) u86 86),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2411 109),(R Z6112 u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z163,Z3656,(R Z7030 u64 64),Z163⟩,⟨Z998,Z4548,Z7787,Z998⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z5296 u15 15) u79 79),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2587 49),(R Z6292 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z355,Z3882,Z7251,Z355⟩,⟨(R u56 (R u24 Z1208 24) 56),(R (R Z4782 u15 15) u79 79),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u39 Z2031 39),(R Z5463 u86 86),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u56 (R u24 Z2850 24) 56),Z6442,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z511,Z4136,(R Z7442 u80 80),Z511⟩,⟨Z1411,(R Z4981 u100 100),Z1411,Z1411⟩,⟨(R u108 Z2225 108),Z5947,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u124 (R u108 Z3095 108) 124),Z6660,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3451,(R Z6847 u64 64),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4334 u86 86),Z7689,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1564 29),(R (R (R Z5213 u15 15) u79 79) u86 86),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2485 u80 80),Z6156,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z192 u100 100),Z3718,Z7087,(R Z192 u100 100)⟩,⟨Z1024,Z4599,(R Z7845 u64 64),Z1024⟩,⟨(R Z1842 u44 44),Z5327,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2628,(R Z6328 u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u24 Z372 24),Z3996,(R Z7298 u80 80),(R u24 Z372 24)⟩,⟨(R u93 Z1287 93),Z4817,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 Z2050 56),Z5526,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R Z2972 u60 60),Z6524,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z562,Z4168,(R Z7464 u80 80),Z562⟩,⟨(R Z1438 u60 60),(R (R (R Z5058 u15 15) u79 79) u86 86),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u45 Z2301 45),Z5992,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3183,(R Z6688 u64 64),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3500,Z6875,(R u65 Z68 65)⟩,⟨(R Z931 u86 86),Z4396,(R Z7729 u64 64),(R Z931 u86 86)⟩,⟨(R Z1655 u80 80),(R (R Z5235 u15 15) u79 79),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2514 113),Z6198,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z263,Z3763,(R Z7173 u80 80),Z263⟩,⟨(R u93 Z1083 93),Z4687,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1947,(R Z5363 u100 100),Z1947,Z1947⟩,⟨(R u56 Z2745 56),Z6364,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4055 u15 15) u79 79),Z7365,(R u65 Z441 65)⟩,⟨Z1347,Z4916,Z1347,Z1347⟩,⟨Z2154,Z5623,Z2154,Z2154⟩,⟨(R Z3020 u60 60),Z6558,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4203 u15 15) u79 79),Z7493,(R Z590 u44 44)⟩,⟨(R u124 Z1454 124),Z5079,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2325 109),(R Z6028 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3261,Z6750,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3613,(R (R Z6945 u64 64) u80 80),(R u65 Z116 65)⟩,⟨Z979,Z4466,Z7757,Z979⟩,⟨Z1735,(R (R (R Z5258 u15 15) u79 79) u100 100),Z1735,Z1735⟩,⟨(R u49 Z2532 49),Z6250,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z297 u86 86),Z3850,(R Z7199 u80 80),(R Z297 u86 86)⟩,⟨Z1165,(R Z4753 u86 86),Z1165,Z1165⟩,⟨Z1971,(R Z5432 u86 86),Z1971,Z1971⟩,⟨(R u56 Z2796 56),(R Z6400 u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z486,Z4094,(R Z7407 u80 80),Z486⟩,⟨Z1369,Z4939,Z1369,Z1369⟩,⟨Z2189,Z5733,Z2189,Z2189⟩,⟨Z3051,(R Z6598 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4234 u15 15) u79 79),Z7536,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1488 93),Z5139,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2358 109),Z6070,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3320,(R Z6778 u64 64),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3373,Z6813,(R u65 Z23 65)⟩,⟨Z791,(R Z4314 u86 86),Z7591,Z791⟩,⟨(R u29 Z1508 29),(R (R (R Z5198 u15 15) u79 79) u100 100),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2450,Z6126,Z2450,Z2450⟩⟩,⟨⟨Z167,Z3675,Z7054,Z167⟩,⟨(R u24 Z1002 24),(R Z4562 u100 100),Z7803,(R u24 Z1002 24)⟩,⟨(R Z1817 u103 103),(R (R Z5305 u15 15) u79 79),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2591 49),(R Z6298 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u24 Z359 24),Z3886,Z7259,(R u24 Z359 24)⟩,⟨(R u24 Z1212 24),(R Z4789 u100 100),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u39 Z2035 39),(R Z5475 u86 86),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u49 Z2895 49),Z6494,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z533 u15 15),Z4144,(R Z7447 u80 80),(R Z533 u15 15)⟩,⟨Z1415,Z5000,Z1415,Z1415⟩,⟨(R u124 (R u108 Z2271 108) 124),Z5962,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u124 Z3100 124),Z6668,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3456,(R Z6855 u64 64),(R u1 Z40 1)⟩,⟨Z883,(R Z4350 u86 86),(R Z7696 u64 64),Z883⟩,⟨(R u93 Z1581 93),(R (R (R Z5220 u15 15) u79 79) u86 86),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2494 49),Z6170,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z218,Z3733,Z7093,Z218⟩,⟨Z1031,Z4615,Z1031,Z1031⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5335,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u124 Z2669 124),(R Z6338 u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z392,Z4007,(R Z7305 u80 80),Z392⟩,⟨Z1307,Z4854,Z1307,Z1307⟩,⟨(R (R Z2080 u103 103) u120 120),Z5566,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z2979,Z6533,Z2979,Z2979⟩⟩,⟨⟨Z566,Z4184,(R Z7477 u80 80),Z566⟩,⟨Z1442,(R (R Z5062 u15 15) u79 79),Z1442,Z1442⟩,⟨(R u45 Z2312 45),Z6000,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3207,Z6696,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z88,Z3506,(R Z6886 u80 80),Z88⟩,⟨Z936,(R Z4430 u100 100),Z7737,Z936⟩,⟨Z1659,(R (R Z5241 u15 15) u79 79),Z1659,Z1659⟩,⟨(R u113 Z2518 113),Z6210,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z270,Z3773,Z7179,Z270⟩,⟨(R u24 Z1106 24),Z4732,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1951,(R Z5373 u100 100),Z1951,Z1951⟩,⟨Z2754,Z6370,Z2754,Z2754⟩⟩,⟨⟨Z459,(R Z4064 u86 86),(R Z7376 u64 64),Z459⟩,⟨Z1353,(R (R Z4923 u15 15) u79 79),Z1353,Z1353⟩,⟨(R Z2159 u44 44),(R Z5653 u100 100),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z3028 124),(R Z6566 u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4210 u15 15) u79 79),(R Z7500 u64 64),(R u108 Z595 108)⟩,⟨(R u124 Z1458 124),(R Z5090 u86 86),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2330 45),Z6038,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3294,Z6756,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3619,Z6951,(R u65 Z126 65)⟩,⟨Z985,Z4507,(R Z7762 u64 64),Z985⟩,⟨(R Z1759 u100 100),(R (R Z5263 u15 15) u79 79),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2552 113),Z6258,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u39 Z310 39),Z3861,Z7206,(R u39 Z310 39)⟩,⟨(R Z1195 u88 88),Z4763,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1975,(R Z5437 u86 86),Z1975,Z1975⟩,⟨Z2828,Z6412,Z2828,Z2828⟩⟩,⟨⟨Z496,Z4102,(R Z7413 u80 80),Z496⟩,⟨Z1380,Z4947,Z1380,Z1380⟩,⟨Z2207,Z5745,Z2207,Z2207⟩,⟨(R u124 Z3082 124),Z6610,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z685,(R (R Z4247 u15 15) u79 79),Z7542,Z685⟩,⟨(R u93 Z1492 93),Z5146,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2362 109),Z6086,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3328,(R Z6784 u80 80),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3382,Z6831,(R u65 Z27 65)⟩,⟨Z795,(R Z4320 u86 86),Z7606,Z795⟩,⟨(R u93 Z1529 93),(R (R Z5203 u15 15) u79 79),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2459 u64 64),Z6134,(R Z2459 u64 64),(R Z2459 u64 64)⟩⟩,⟨⟨Z178,Z3682,(R Z7074 u80 80),Z178⟩,⟨(R u24 Z1006 24),(R Z4568 u100 100),(R Z7807 u64 64),(R u24 Z1006 24)⟩,⟨Z1824,(R Z5314 u86 86),Z1824,Z1824⟩,⟨(R u113 Z2605 113),(R Z6309 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u24 Z363 24),Z3978,Z7267,(R u24 Z363 24)⟩,⟨(R u56 (R u24 Z1217 24) 56),(R Z4801 u86 86),(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R u39 Z2039 39),(R Z5488 u86 86),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u113 Z2933 113),Z6502,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z542,(R Z4150 u100 100),(R Z7453 u80 80),Z542⟩,⟨Z1421,Z5007,Z1421,Z1421⟩,⟨(R u124 (R u108 Z2280 108) 124),(R Z5970 u80 80),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6676,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3472,Z6860,(R u1 Z44 1)⟩,⟨Z906,(R Z4366 u86 86),(R Z7704 u64 64),Z906⟩,⟨(R u93 Z1594 93),(R (R Z5224 u15 15) u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2506 113),Z6178,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3739,(R Z7144 u64 64),(R u65 Z233 65)⟩,⟨(R Z1038 u88 88),Z4651,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1924,(R Z5342 u100 100),Z1924,Z1924⟩,⟨(R u113 Z2708 113),(R Z6344 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4027,(R Z7352 u64 64),(R (R Z403 u80 80) u88 88)⟩,⟨Z1322,(R (R Z4904 u15 15) u79 79),Z1322,Z1322⟩,⟨(R u109 Z2121 109),Z5589,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2987 124),Z6538,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z571,(R (R Z4192 u15 15) u79 79),(R Z7481 u80 80),Z571⟩,⟨(R u124 Z1446 124),(R (R Z5067 u15 15) u79 79),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2317 109),Z6012,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3232 u64 64),(R Z6706 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3575,(R Z6932 u80 80),(R u1 Z92 1)⟩,⟨Z960,Z4442,Z7742,Z960⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5247 u15 15) u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2523 49),Z6222,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z282,Z3797,(R Z7188 u80 80),Z282⟩,⟨Z1114,(R Z4736 u86 86),Z1114,Z1114⟩,⟨Z1960,Z5388,Z1960,Z1960⟩,⟨(R (R Z2782 u86 86) u120 120),Z6380,(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩⟩,⟨⟨Z466,Z4079,(R Z7394 u64 64),Z466⟩,⟨Z1357,(R (R (R Z4927 u15 15) u79 79) u100 100),Z1357,Z1357⟩,⟨(R u108 Z2164 108),Z5658,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u124 Z3032 124),Z6578,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z605,(R (R (R Z4216 u15 15) u79 79) u100 100),Z7517,Z605⟩,⟨(R u29 Z1472 29),(R Z5100 u86 86),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2334 45),Z6046,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3302 124),(R Z6763 u64 64),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3635,Z7004,(R u65 Z130 65)⟩,⟨(R u24 Z990 24),Z4526,Z7772,(R u24 Z990 24)⟩,⟨Z1763,(R (R (R Z5275 u15 15) u79 79) u100 100),Z1763,Z1763⟩,⟨(R u113 Z2556 113),Z6270,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z347 u79 79),Z3874,(R Z7214 u64 64),(R Z347 u79 79)⟩,⟨(R Z1199 u88 88),(R (R Z4771 u15 15) u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u39 Z1987 39),(R Z5447 u86 86),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6420,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z502,Z4119,(R Z7418 u80 80),Z502⟩,⟨Z1394,(R Z4955 u86 86),Z1394,Z1394⟩,⟨(R Z2212 u44 44),Z5816,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3087 124),Z6618,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z693,(R Z4254 u86 86),Z7552,Z693⟩,⟨(R u93 Z1496 93),Z5158,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2382,Z6096,Z2382,Z2382⟩,⟨Z3337,(R Z6790 u80 80),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3355,Z6798,(R u1 Z11 1)⟩,⟨(R Z719 u80 80),(R Z4274 u100 100),Z7559,(R Z719 u80 80)⟩,⟨(R u29 Z1501 29),Z5181,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2394 45),Z6106,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z160,Z3644,(R Z7026 u64 64),Z160⟩,⟨(R u24 Z995 24),Z4534,Z7783,(R u24 Z995 24)⟩,⟨(R u39 Z1782 39),(R (R Z5284 u15 15) u79 79),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2577 49),Z6282,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3879,Z7243,(R (R Z352 u79 79) u103 103)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R (R Z4777 u15 15) u79 79),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u39 Z2001 39),(R Z5455 u86 86),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u56 Z2843 56),Z6434,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z508,Z4128,(R Z7436 u80 80),Z508⟩,⟨Z1408,Z4977,Z1408,Z1408⟩,⟨(R u108 Z2222 108),Z5935,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z6654,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3428,Z6843,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4328 u86 86),Z7625,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1554 29),(R (R (R Z5210 u15 15) u79 79) u86 86),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u108 Z2472 108),Z6148,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R Z189 u100 100),Z3710,Z7082,(R Z189 u100 100)⟩,⟨Z1018,(R Z4588 u100 100),(R Z7836 u64 64),Z1018⟩,⟨Z1834,(R Z5321 u86 86),Z1834,Z1834⟩,⟨(R u113 Z2616 113),(R Z6318 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u24 Z369 24),(R Z3991 u86 86),(R Z7289 u64 64),(R u24 Z369 24)⟩,⟨(R u29 Z1255 29),(R Z4812 u86 86),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2045,Z5514,Z2045,Z2045⟩,⟨Z2965,Z6518,Z2965,Z2965⟩⟩,⟨⟨(R Z559 u79 79),Z4162,(R (R Z7460 u64 64) u80 80),(R Z559 u79 79)⟩,⟨Z1434,Z5027,Z1434,Z1434⟩,⟨(R u45 Z2297 45),Z5986,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3179 u64 64),Z6683,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3495,Z6872,(R u65 Z65 65)⟩,⟨Z925,(R Z4382 u100 100),Z7723,Z925⟩,⟨Z1645,(R (R Z5230 u15 15) u79 79),Z1645,Z1645⟩,⟨(R u113 Z2511 113),Z6192,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z256,Z3760,Z7163,Z256⟩,⟨(R u29 Z1056 29),Z4670,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1943,Z5356,Z1943,Z1943⟩,⟨Z2731,Z6358,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z420 1),Z4050,(R Z7361 u64 64),(R u1 Z420 1)⟩,⟨Z1330,(R Z4911 u100 100),Z1330,Z1330⟩,⟨Z2144,Z5606,Z2144,Z2144⟩,⟨Z2999,Z6552,Z2999,Z2999⟩⟩,⟨⟨Z582,(R (R Z4198 u15 15) u79 79),(R (R Z7487 u64 64) u80 80),Z582⟩,⟨Z1451,Z5074,Z1451,Z1451⟩,⟨(R u109 Z2322 109),Z6022,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3258,Z6742,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3594,(R Z6941 u80 80),(R u1 Z103 1)⟩,⟨Z970,Z4451,(R Z7747 u64 64),Z970⟩,⟨Z1712,(R (R Z5253 u15 15) u79 79),Z1712,Z1712⟩,⟨(R u49 Z2529 49),Z6238,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3842,(R Z7196 u80 80),(R Z294 u86 86)⟩,⟨(R u24 Z1155 24),Z4744,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1966,(R Z5426 u86 86),Z1966,Z1966⟩,⟨Z2787,Z6394,Z2787,Z2787⟩⟩,⟨⟨Z477,Z4086,(R Z7403 u80 80),Z477⟩,⟨Z1364,(R (R Z4935 u15 15) u79 79),Z1364,Z1364⟩,⟨(R u108 Z2178 108),Z5719,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3041,Z6590,Z3041,Z3041⟩⟩,⟨⟨Z618,(R (R Z4228 u15 15) u79 79),Z7531,Z618⟩,⟨(R u93 Z1485 93),Z5125,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2339 45),Z6064,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3317,Z6773,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3368,(R Z6805 u64 64),(R u65 Z20 65)⟩,⟨Z788,Z4294,Z7583,Z788⟩,⟨(R u29 Z1505 29),(R (R Z5194 u15 15) u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2420 109),Z6114,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z164,Z3671,(R Z7033 u64 64),Z164⟩,⟨Z999,Z4551,Z7789,Z999⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5297 u15 15) u79 79),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2588 49),(R Z6293 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u24 Z356 24),Z3883,Z7252,(R u24 Z356 24)⟩,⟨(R u24 Z1209 24),(R (R Z4783 u15 15) u79 79),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u39 Z2032 39),(R (R Z5464 u86 86) u100 100),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6444,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z512,Z4138,(R (R Z7443 u64 64) u80 80),Z512⟩,⟨Z1412,Z4982,Z1412,Z1412⟩,⟨Z2235,Z5954,Z2235,Z2235⟩,⟨(R u124 Z3096 124),Z6662,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3452,Z6848,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4336 u86 86),Z7691,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1566 29),(R (R (R Z5215 u15 15) u79 79) u86 86),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2490 49),Z6162,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z193 u100 100),Z3719,Z7089,(R Z193 u100 100)⟩,⟨Z1025,Z4602,Z7846,Z1025⟩,⟨(R Z1844 u44 44),Z5328,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u56 Z2647 56),(R Z6330 u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z380,Z3998,(R Z7299 u80 80),Z380⟩,⟨(R u93 Z1292 93),(R Z4839 u100 100),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2071,Z5535,Z2071,Z2071⟩,⟨(R u124 Z2973 124),Z6528,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z563 u79 79),Z4170,(R Z7466 u80 80),(R Z563 u79 79)⟩,⟨(R Z1439 u60 60),(R (R Z5059 u15 15) u79 79),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u45 Z2302 45),Z5994,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3195,Z6690,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3501,Z6876,(R u65 Z69 65)⟩,⟨(R Z932 u86 86),Z4420,Z7733,(R Z932 u86 86)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5236 u15 15) u79 79),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),Z6200,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z267,Z3764,Z7175,Z267⟩,⟨(R Z1091 u86 86),Z4688,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1948,Z5364,Z1948,Z1948⟩,⟨(R u56 Z2748 56),Z6366,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4056 u15 15) u79 79),(R Z7369 u64 64),(R u65 Z446 65)⟩,⟨Z1348,Z4919,Z1348,Z1348⟩,⟨Z2156,Z5632,Z2156,Z2156⟩,⟨(R Z3021 u60 60),Z6560,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4204 u15 15) u79 79),Z7495,(R Z591 u44 44)⟩,⟨(R u124 Z1455 124),Z5081,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2326 109),Z6030,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3263,Z6753,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3614,Z6948,(R u65 Z117 65)⟩,⟨Z980,(R Z4476 u100 100),(R Z7758 u64 64),Z980⟩,⟨Z1736,(R (R Z5259 u15 15) u79 79),Z1736,Z1736⟩,⟨(R u113 Z2549 113),Z6252,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z298 u86 86),Z3854,(R Z7200 u80 80),(R Z298 u86 86)⟩,⟨Z1167,Z4755,Z1167,Z1167⟩,⟨Z1972,(R (R Z5433 u86 86) u100 100),Z1972,Z1972⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6406,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z488,Z4096,(R Z7408 u80 80),Z488⟩,⟨Z1370,Z4940,Z1370,Z1370⟩,⟨Z2203,Z5736,Z2203,Z2203⟩,⟨(R u124 Z3079 124),(R Z6600 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4235 u15 15) u79 79),(R Z7538 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1489 93),Z5141,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2359 109),Z6078,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3321,(R Z6779 u80 80),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3375,Z6815,(R u65 Z24 65)⟩,⟨Z792,(R Z4316 u86 86),Z7592,Z792⟩,⟨(R u29 Z1509 29),(R (R Z5199 u15 15) u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6128,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨Z172,Z3677,(R Z7068 u80 80),Z172⟩,⟨Z1003,(R Z4563 u100 100),Z7804,Z1003⟩,⟨Z1819,(R (R Z5306 u15 15) u79 79),Z1819,Z1819⟩,⟨(R u113 Z2602 113),(R Z6300 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z360,Z3954,Z7260,Z360⟩,⟨(R u56 (R u24 Z1214 24) 56),Z4790,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z5476 u86 86),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u113 Z2921 113),Z6496,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z536,Z4146,(R Z7448 u80 80),Z536⟩,⟨Z1416,(R Z5002 u100 100),Z1416,Z1416⟩,⟨(R u124 (R u108 Z2274 108) 124),Z5964,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3105,(R Z6670 u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3458,Z6857,(R u1 Z41 1)⟩,⟨Z894,(R Z4352 u86 86),Z7697,Z894⟩,⟨(R u93 Z1583 93),(R (R (R Z5221 u15 15) u79 79) u86 86),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2497 49),(R Z6173 u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3735,Z7123,(R u65 Z221 65)⟩,⟨Z1035,Z4616,Z1035,Z1035⟩,⟨(R u109 Z1905 109),Z5339,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2677 u100 100) u120 120),(R Z6341 u80 80),(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4010 u100 100),(R (R Z7306 u64 64) u80 80),(R (R Z400 u80 80) u88 88)⟩,⟨Z1310,Z4857,Z1310,Z1310⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),Z5571,(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨(R u124 Z2983 124),Z6534,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z567,Z4188,(R (R Z7478 u64 64) u80 80),Z567⟩,⟨(R u124 Z1443 124),(R (R (R Z5063 u15 15) u79 79) u100 100),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2313 109),Z6006,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3208,(R Z6698 u64 64),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3546,(R Z6902 u80 80),(R u1 Z89 1)⟩,⟨Z941,(R Z4432 u100 100),Z7738,Z941⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5242 u15 15) u79 79),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2519 113),Z6212,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z273,Z3774,Z7180,Z273⟩,⟨(R u24 Z1107 24),Z4733,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1953,(R Z5375 u100 100),Z1953,Z1953⟩,⟨Z2768,Z6371,Z2768,Z2768⟩⟩,⟨⟨Z460,Z4070,Z7383,Z460⟩,⟨Z1354,(R (R Z4924 u15 15) u79 79),Z1354,Z1354⟩,⟨(R Z2160 u44 44),Z5654,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u124 Z3029 124),(R Z6568 u64 64),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z599,(R (R Z4211 u15 15) u79 79),Z7513,Z599⟩,⟨(R u124 Z1459 124),(R (R Z5092 u86 86) u100 100),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2331 45),Z6040,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3296 124),Z6758,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,Z6953,(R u65 Z127 65)⟩,⟨Z986,(R Z4516 u100 100),(R Z7765 u64 64),Z986⟩,⟨(R Z1760 u100 100),(R (R Z5266 u15 15) u79 79),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2553 113),Z6260,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z321 u15 15),Z3866,Z7207,(R Z321 u15 15)⟩,⟨(R Z1196 u88 88),(R (R Z4768 u15 15) u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1976,(R Z5438 u86 86),Z1976,Z1976⟩,⟨Z2831,Z6414,Z2831,Z2831⟩⟩,⟨⟨Z497,Z4104,(R Z7414 u80 80),Z497⟩,⟨Z1383,Z4950,Z1383,Z1383⟩,⟨Z2209,Z5752,Z2209,Z2209⟩,⟨(R u124 Z3083 124),Z6612,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z686,(R (R Z4248 u15 15) u79 79),Z7543,Z686⟩,⟨(R u93 Z1493 93),Z5147,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2363 109),Z6090,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3331,(R Z6785 u80 80),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3385,Z6833,(R u65 Z28 65)⟩,⟨Z796,(R Z4322 u86 86),Z7607,Z796⟩,⟨(R u93 Z1530 93),(R (R Z5206 u15 15) u79 79),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2460 u44 44) u64 64),Z6136,(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩⟩,⟨⟨Z179,Z3684,(R Z7076 u80 80),Z179⟩,⟨(R u24 Z1007 24),(R Z4582 u100 100),Z7808,(R u24 Z1007 24)⟩,⟨Z1825,(R Z5315 u86 86),Z1825,Z1825⟩,⟨(R u113 Z2612 113),(R Z6310 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z364,(R (R Z3983 u15 15) u79 79),(R Z7271 u64 64),Z364⟩,⟨(R u24 Z1218 24),(R Z4802 u86 86),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u56 (R u39 Z2040 39) 56),(R Z5493 u86 86),(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R u113 Z2934 113),Z6504,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z546,(R Z4151 u100 100),(R Z7455 u80 80),Z546⟩,⟨Z1424,Z5010,Z1424,Z1424⟩,⟨(R u108 Z2281 108),Z5974,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6678,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3488,Z6861,(R u1 Z45 1)⟩,⟨Z907,(R Z4368 u86 86),Z7706,Z907⟩,⟨Z1606,(R (R (R Z5225 u15 15) u79 79) u100 100),Z1606,Z1606⟩,⟨(R u113 Z2507 113),Z6180,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3741,Z7146,(R u65 Z239 65)⟩,⟨Z1039,Z4652,Z1039,Z1039⟩,⟨Z1931,Z5345,Z1931,Z1931⟩,⟨(R u113 Z2713 113),(R (R Z6346 u64 64) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4031,Z7353,(R (R Z404 u80 80) u88 88)⟩,⟨Z1323,Z4905,Z1323,Z1323⟩,⟨(R u109 Z2122 109),Z5591,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2988 124),Z6540,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z573,(R (R (R Z4193 u15 15) u79 79) u86 86),(R (R Z7482 u64 64) u80 80),Z573⟩,⟨Z1447,(R (R Z5068 u15 15) u79 79),Z1447,Z1447⟩,⟨(R u109 Z2318 109),Z6014,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3234 u64 64),(R Z6708 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3581,(R Z6936 u80 80),(R u1 Z99 1)⟩,⟨Z962,Z4444,Z7743,Z962⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5248 u15 15) u79 79) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2524 49),Z6224,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z284,Z3799,(R Z7191 u80 80),Z284⟩,⟨Z1148,Z4737,Z1148,Z1148⟩,⟨Z1961,Z5410,Z1961,Z1961⟩,⟨(R (R Z2783 u86 86) u120 120),Z6382,(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨Z469,Z4080,(R Z7398 u80 80),Z469⟩,⟨Z1358,(R (R Z4928 u15 15) u79 79),Z1358,Z1358⟩,⟨(R u108 Z2166 108),(R Z5666 u100 100),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u124 Z3033 124),Z6580,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4219 u15 15) u79 79),Z7522,(R u108 Z606 108)⟩,⟨(R u29 Z1475 29),(R Z5101 u86 86),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2335 45),Z6050,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3303 124),(R Z6764 u80 80),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩,⟨⟨⟨Z139,Z3637,Z7010,Z139⟩,⟨Z991,Z4527,Z7773,Z991⟩,⟨Z1765,(R (R (R Z5276 u15 15) u79 79) u100 100),Z1765,Z1765⟩,⟨(R u113 Z2557 113),Z6272,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3875,Z7224,(R (R Z348 u79 79) u103 103)⟩,⟨Z1200,(R (R Z4772 u15 15) u79 79),Z1200,Z1200⟩,⟨(R u39 Z1990 39),(R Z5448 u86 86),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6426,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z503,Z4120,(R Z7421 u80 80),Z503⟩,⟨Z1395,(R Z4957 u86 86),Z1395,Z1395⟩,⟨(R u108 Z2217 108),Z5842,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z6620,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨Z694,(R Z4256 u86 86),Z7553,Z694⟩,⟨(R u93 Z1497 93),Z5159,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2383 45),(R Z6098 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3339,(R Z6791 u80 80),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3357,Z6800,(R u1 Z12 1)⟩,⟨(R Z720 u80 80),Z4286,(R Z7560 u64 64),(R Z720 u80 80)⟩,⟨(R u29 Z1502 29),Z5182,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6108,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z161,Z3649,Z7027,Z161⟩,⟨(R u24 Z996 24),Z4546,Z7784,(R u24 Z996 24)⟩,⟨(R u39 Z1783 39),(R (R Z5292 u15 15) u79 79),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2578 49),Z6286,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z353,Z3880,Z7248,Z353⟩,⟨(R u24 Z1206 24),(R (R Z4778 u15 15) u79 79),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u39 Z2002 39),(R Z5457 u86 86),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u56 (R u24 Z2844 24) 56),Z6436,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z509,(R Z4130 u86 86),(R Z7438 u80 80),Z509⟩,⟨Z1409,Z4979,Z1409,Z1409⟩,⟨(R u108 Z2223 108),Z5939,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u124 Z3093 124),Z6656,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3430,Z6845,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4330 u86 86) u100 100),(R Z7626 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1555 29),(R (R (R Z5211 u15 15) u79 79) u86 86),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u108 Z2473 108),Z6150,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R Z190 u100 100),Z3712,Z7084,(R Z190 u100 100)⟩,⟨Z1019,Z4595,(R Z7839 u64 64),Z1019⟩,⟨Z1837,(R Z5322 u86 86),Z1837,Z1837⟩,⟨(R u113 Z2617 113),(R Z6320 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u24 Z370 24),(R Z3992 u86 86),(R Z7296 u80 80),(R u24 Z370 24)⟩,⟨(R u93 Z1281 93),Z4815,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 Z2047 56),Z5521,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z2969 u60 60),Z6520,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R Z560 u79 79),Z4164,(R Z7462 u80 80),(R Z560 u79 79)⟩,⟨(R Z1435 u60 60),Z5028,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u45 Z2298 45),Z5988,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3181 u64 64),Z6684,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3496,(R Z6873 u64 64),(R u65 Z66 65)⟩,⟨Z929,(R Z4384 u100 100),Z7725,Z929⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5233 u15 15) u79 79),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2512 113),Z6194,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z261,Z3761,Z7165,Z261⟩,⟨(R u29 Z1062 29),Z4671,(R u29 Z1062 29),(R u29 Z1062 29)⟩,⟨Z1945,Z5357,Z1945,Z1945⟩,⟨Z2734,Z6360,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z434 65),Z4052,Z7362,(R u65 Z434 65)⟩,⟨Z1341,Z4912,Z1341,Z1341⟩,⟨Z2145,Z5607,Z2145,Z2145⟩,⟨Z3015,Z6554,Z3015,Z3015⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4199 u15 15) u79 79),(R (R Z7488 u64 64) u80 80),(R Z587 u44 44)⟩,⟨(R u124 Z1452 124),Z5075,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2323 109),Z6024,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3259,Z6748,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3595,(R Z6942 u80 80),(R u1 Z104 1)⟩,⟨Z971,Z4452,Z7754,Z971⟩,⟨Z1723,(R (R Z5256 u15 15) u79 79),Z1723,Z1723⟩,⟨(R u49 Z2530 49),Z6242,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z295,Z3843,(R Z7197 u80 80),Z295⟩,⟨(R u24 Z1158 24),Z4746,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1968,(R Z5429 u86 86),Z1968,Z1968⟩,⟨(R u56 (R u39 Z2793 39) 56),Z6396,(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨Z478,Z4087,(R Z7405 u80 80),Z478⟩,⟨Z1367,(R (R Z4936 u15 15) u79 79),Z1367,Z1367⟩,⟨Z2182,Z5723,Z2182,Z2182⟩,⟨Z3042,Z6594,Z3042,Z3042⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4231 u15 15) u79 79),Z7533,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1486 93),Z5127,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2356 109),Z6066,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3318,Z6774,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3370,Z6807,(R u65 Z21 65)⟩,⟨Z789,Z4296,(R Z7587 u64 64),Z789⟩,⟨(R u29 Z1506 29),(R (R Z5196 u15 15) u79 79),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6118,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩⟩,⟨⟨Z165,Z3672,(R Z7038 u80 80),Z165⟩,⟨(R u24 Z1000 24),(R Z4553 u100 100),(R Z7790 u64 64),(R u24 Z1000 24)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5301 u15 15) u79 79),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2589 49),(R Z6294 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z357,Z3884,Z7255,Z357⟩,⟨(R u56 (R u24 Z1210 24) 56),(R Z4784 u86 86),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u56 (R u39 Z2033 39) 56),(R (R Z5466 u86 86) u100 100),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u56 (R u24 Z2856 24) 56),(R Z6446 u64 64),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z522,Z4140,(R Z7444 u80 80),Z522⟩,⟨Z1413,Z4991,Z1413,Z1413⟩,⟨Z2241,Z5958,Z2241,Z2241⟩,⟨(R u124 (R u108 Z3097 108) 124),Z6664,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3454,Z6851,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4342 u86 86),Z7692,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1568 29),(R (R (R Z5216 u15 15) u79 79) u86 86),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2492 49),Z6164,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3721,Z7091,(R u1 Z195 1)⟩,⟨Z1029,Z4603,(R Z7848 u64 64),Z1029⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5330 u100 100),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2652 u60 60),(R Z6334 u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z383,Z3999,(R Z7301 u80 80),Z383⟩,⟨(R u93 Z1293 93),(R Z4849 u100 100),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),Z5541,(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨(R u124 Z2976 124),(R Z6530 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z564 u79 79),Z4182,(R (R Z7467 u64 64) u80 80),(R Z564 u79 79)⟩,⟨Z1440,(R (R Z5060 u15 15) u79 79),Z1440,Z1440⟩,⟨(R u45 Z2303 45),Z5996,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3205,Z6692,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3503,(R Z6877 u64 64),(R u65 Z70 65)⟩,⟨Z933,Z4422,Z7735,Z933⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R (R Z5237 u15 15) u79 79) u100 100),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),Z6202,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z268,Z3765,Z7177,Z268⟩,⟨(R u24 Z1096 24),Z4692,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1949,Z5366,Z1949,Z1949⟩,⟨(R u56 Z2749 56),Z6368,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u65 Z447 65),Z4058,Z7371,(R u65 Z447 65)⟩,⟨Z1349,(R (R Z4921 u15 15) u79 79),Z1349,Z1349⟩,⟨(R Z2157 u44 44),Z5637,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3023 u60 60),Z6562,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z593,(R (R Z4207 u15 15) u79 79),Z7496,Z593⟩,⟨Z1456,Z5083,Z1456,Z1456⟩,⟨(R u109 Z2328 109),Z6034,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3291 124),Z6754,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3615,Z6949,(R u65 Z118 65)⟩,⟨Z982,Z4486,Z7759,Z982⟩,⟨Z1737,(R (R Z5261 u15 15) u79 79),Z1737,Z1737⟩,⟨(R u113 Z2550 113),Z6254,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z299 u86 86),Z3856,(R (R Z7201 u64 64) u80 80),(R Z299 u86 86)⟩,⟨Z1187,Z4757,Z1187,Z1187⟩,⟨Z1973,(R Z5434 u86 86),Z1973,Z1973⟩,⟨(R u39 Z2801 39),Z6408,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z491,Z4098,(R Z7409 u80 80),Z491⟩,⟨Z1374,Z4941,Z1374,Z1374⟩,⟨Z2204,Z5737,Z2204,Z2204⟩,⟨(R u124 Z3080 124),Z6606,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z671,(R (R Z4236 u15 15) u79 79),Z7540,Z671⟩,⟨(R u93 Z1490 93),Z5142,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2360 109),Z6080,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3324,(R Z6782 u80 80),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3376,Z6829,(R u65 Z25 65)⟩,⟨Z793,(R Z4318 u86 86),Z7599,Z793⟩,⟨(R u29 Z1510 29),(R (R Z5201 u15 15) u79 79),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2457 u44 44),Z6130,(R Z2457 u44 44),(R Z2457 u44 44)⟩⟩,⟨⟨Z173,Z3679,(R Z7072 u80 80),Z173⟩,⟨Z1004,(R Z4564 u100 100),Z7805,Z1004⟩,⟨Z1821,(R (R Z5312 u15 15) u79 79),Z1821,Z1821⟩,⟨(R u113 Z2603 113),(R Z6306 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u24 Z361 24),Z3974,(R Z7264 u64 64),(R u24 Z361 24)⟩,⟨(R u24 Z1215 24),(R Z4799 u86 86),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u39 Z2037 39),(R Z5479 u86 86),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u113 Z2927 113),Z6498,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z537 u15 15),Z4147,(R Z7451 u80 80),(R Z537 u15 15)⟩,⟨Z1418,Z5005,Z1418,Z1418⟩,⟨(R u108 Z2275 108),Z5966,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6672 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3469,Z6858,(R u1 Z42 1)⟩,⟨Z904,(R Z4362 u86 86),Z7699,Z904⟩,⟨(R u93 Z1590 93),(R (R Z5222 u15 15) u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2502 49),(R Z6174 u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3737,Z7132,(R u65 Z226 65)⟩,⟨(R Z1036 u88 88),Z4620,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 Z1906 109),Z5340,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2681,(R Z6342 u80 80),Z2681,Z2681⟩⟩,⟨⟨(R Z401 u80 80),(R Z4011 u100 100),Z7311,(R Z401 u80 80)⟩,⟨Z1319,(R Z4859 u100 100),Z1319,Z1319⟩,⟨(R u45 Z2084 45),Z5576,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2984 124),Z6535,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z568,(R (R Z4190 u15 15) u79 79),(R Z7479 u80 80),Z568⟩,⟨Z1444,(R (R Z5064 u15 15) u79 79),Z1444,Z1444⟩,⟨(R u109 Z2315 109),Z6008,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3209,(R Z6700 u64 64),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3564,Z6907,(R u1 Z90 1)⟩,⟨Z957,Z4435,Z7739,Z957⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5245 u15 15) u79 79),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2521 113),Z6214,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z275,Z3793,Z7183,Z275⟩,⟨(R u24 Z1108 24),(R (R Z4734 u15 15) u79 79),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1954,(R Z5376 u100 100),Z1954,Z1954⟩,⟨Z2777,Z6372,Z2777,Z2777⟩⟩,⟨⟨Z462,Z4072,Z7390,Z462⟩,⟨Z1355,(R (R Z4925 u15 15) u79 79),Z1355,Z1355⟩,⟨Z2161,Z5656,Z2161,Z2161⟩,⟨(R u124 Z3030 124),Z6570,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4212 u15 15) u79 79),Z7514,(R u108 Z600 108)⟩,⟨(R u29 Z1468 29),(R Z5093 u86 86),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2332 45),(R Z6042 u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3297 124),Z6759,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3632,Z6987,(R u65 Z128 65)⟩,⟨Z988,Z4519,Z7770,Z988⟩,⟨(R Z1761 u100 100),(R (R Z5267 u15 15) u79 79),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2554 113),Z6262,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z329,Z3868,Z7209,Z329⟩,⟨(R Z1197 u88 88),(R (R (R Z4769 u15 15) u79 79) u86 86),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u39 Z1983 39),(R Z5441 u86 86),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6416,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z498,Z4114,(R Z7415 u80 80),Z498⟩,⟨Z1390,(R Z4953 u86 86),Z1390,Z1390⟩,⟨(R Z2210 u44 44),Z5800,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 (R u108 Z3084 108) 124),Z6614,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨Z688,(R (R Z4251 u15 15) u79 79),Z7544,Z688⟩,⟨(R u93 Z1494 93),(R Z5148 u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2364 109),Z6092,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3333,(R Z6787 u80 80),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3417,Z6834,(R u65 Z29 65)⟩,⟨Z797,(R Z4323 u86 86),Z7618,Z797⟩,⟨(R u93 Z1532 93),(R (R Z5207 u15 15) u79 79),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2461 u44 44) u64 64),Z6138,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩⟩,⟨⟨Z181,Z3688,(R Z7077 u80 80),Z181⟩,⟨(R u24 Z1008 24),(R Z4583 u100 100),Z7810,(R u24 Z1008 24)⟩,⟨Z1828,(R (R Z5317 u86 86) u100 100),Z1828,Z1828⟩,⟨(R u113 Z2613 113),(R Z6312 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z3984 u15 15) u79 79),Z7278,(R u24 Z365 24)⟩,⟨(R u56 (R u24 Z1219 24) 56),(R (R Z4803 u86 86) u100 100),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2041,(R Z5497 u86 86),Z2041,Z2041⟩,⟨Z2942,Z6510,Z2942,Z2942⟩⟩,⟨⟨Z548,(R Z4152 u100 100),(R Z7456 u80 80),Z548⟩,⟨Z1425,(R Z5016 u100 100),Z1425,Z1425⟩,⟨(R u124 (R u108 Z2284 108) 124),Z5976,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6680,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3489,(R Z6862 u64 64),(R u65 Z62 65)⟩,⟨Z908,Z4370,Z7707,Z908⟩,⟨(R u24 Z1620 24),(R (R Z5226 u15 15) u79 79),(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u113 Z2508 113),Z6182,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z244,Z3756,Z7147,Z244⟩,⟨(R Z1040 u88 88),Z4655,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1937,Z5347,Z1937,Z1937⟩,⟨(R u113 Z2714 113),(R (R Z6348 u64 64) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4032,Z7354,(R (R Z405 u80 80) u88 88)⟩,⟨Z1327,(R Z4906 u86 86),Z1327,Z1327⟩,⟨(R u109 Z2128 109),Z5599,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2990,Z6546,Z2990,Z2990⟩⟩,⟨⟨Z576,(R (R (R Z4194 u15 15) u79 79) u86 86),(R Z7484 u80 80),Z576⟩,⟨(R u124 Z1448 124),(R (R Z5071 u15 15) u79 79),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 Z2319 109),Z6016,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3235 u64 64),(R Z6712 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3582,(R Z6937 u80 80),(R u1 Z100 1)⟩,⟨Z967,Z4446,Z7744,Z967⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5249 u15 15) u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2525 49),(R Z6230 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z286,Z3800,(R Z7192 u80 80),Z286⟩,⟨(R u24 Z1149 24),Z4738,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1962,(R Z5418 u86 86),Z1962,Z1962⟩,⟨(R (R Z2784 u86 86) u120 120),Z6386,(R (R Z2784 u86 86) u120 120),(R (R Z2784 u86 86) u120 120)⟩⟩,⟨⟨Z471,(R Z4082 u100 100),(R Z7400 u80 80),Z471⟩,⟨Z1359,(R (R Z4930 u15 15) u79 79),Z1359,Z1359⟩,⟨(R u108 Z2175 108),Z5673,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u124 Z3034 124),Z6582,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4220 u15 15) u79 79),Z7523,(R u108 Z607 108)⟩,⟨(R u29 Z1476 29),Z5103,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2336 45),Z6058,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3306,Z6768,Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z141,Z3639,Z7011,Z141⟩,⟨Z992,Z4528,Z7774,Z992⟩,⟨(R u39 Z1770 39),(R (R Z5278 u15 15) u79 79),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2558 113),Z6274,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3876,Z7238,(R Z349 u103 103)⟩,⟨(R u24 Z1202 24),(R (R Z4773 u15 15) u79 79),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u39 Z1995 39),(R Z5449 u86 86),(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6428,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z504,(R (R Z4123 u15 15) u79 79),(R (R Z7422 u64 64) u80 80),Z504⟩,⟨Z1403,(R Z4961 u86 86),Z1403,Z1403⟩,⟨(R u108 Z2218 108),Z5879,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u124 Z3089 124),Z6622,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z695,Z4258,(R Z7556 u64 64),Z695⟩,⟨(R u93 Z1498 93),Z5163,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6100 u64 64),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3351,(R (R Z6792 u64 64) u80 80),Z3351,Z3351⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36601 ok36601)
