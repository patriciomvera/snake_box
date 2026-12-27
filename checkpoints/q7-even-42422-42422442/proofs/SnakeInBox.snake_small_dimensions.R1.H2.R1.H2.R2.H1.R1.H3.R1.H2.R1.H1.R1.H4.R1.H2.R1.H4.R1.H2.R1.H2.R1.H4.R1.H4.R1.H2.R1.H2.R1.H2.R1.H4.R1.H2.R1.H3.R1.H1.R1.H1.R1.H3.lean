import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s34213 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375401) (lf 127557845188696) (lf 57349)) (node (lf 157232243359766) (lf 95668451049518) (lf 157232243359766) (lf 157232243359766)) (node (lf 12953559221) (lf 783713201681711134) (lf 12953559221) (lf 12953559221)) (node (lf 15101321375) (lf 7674521149379438624776) (lf 15101321375) (lf 15101321375))) (node (node (lf 13745036271623) (lf 3490133) (lf 1153035864956862502) (lf 13745036271623)) (node (lf 101716168335525) (lf 7379382255796850196496) (lf 101716168335525) (lf 101716168335525)) (node (lf 118210990497927) (lf 8265006130714777223212) (lf 118210990497927) (lf 118210990497927)) (node (lf 15369543845) (lf 1153035862943596552) (lf 15369543845) (lf 15369543845))) (node (node (lf 9961448981879698046982) (lf 864780748316999696) (lf 8560226107782356140102) (lf 9961448981879698046982)) (node (lf 25841409253391) (lf 756690509506084888) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388872717) (lf 738675560167014408) (lf 44535388872717) (lf 44535388872717)) (node (lf 202317388120144) (lf 11812372500) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 1677910035) (lf 10940022860) (lf 1677910035) (lf 1677910035)) (node (lf 103916265447573) (lf 900806797362266142) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104419557713788950) (lf 15838961772) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 140753864851644) (lf 114360215797796) (lf 140753864851644) (lf 140753864851644)))) (node (node (node (lf 1597579) (lf 3473717) (lf 17181868148) (lf 1597579)) (node (lf 1466531) (lf 900825483422752832) (lf 1466531) (lf 1466531)) (node (lf 175926223011896) (lf 900806792530427934) (lf 175926223011896) (lf 175926223011896)) (node (lf 141302345441489) (lf 17180983304) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 84122371432581) (lf 3440993) (lf 140749837828152) (lf 84122371432581)) (node (lf 128105521225897) (lf 6346391609265000529936) (lf 128105521225897) (lf 128105521225897)) (node (lf 57729259986953) (lf 864786791604420654) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577847527) (lf 114358605185036) (lf 16577847527) (lf 16577847527))) (node (node (lf 6420178585566483398790) (lf 89620667891736) (lf 1153055660864077932) (lf 6420178585566483398790)) (node (lf 105015105872015) (lf 711652309645639704) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040730767) (lf 936833944040112140) (lf 16040730767) (lf 16040730767)) (node (lf 1675403390463148084) (lf 9002758786880050085908) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 711652314142883974) (lf 810737553727979550) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 7986372647) (lf 94568469659692) (lf 7986372647) (lf 7986372647)) (node (lf 1777753) (lf 882796796832153638) (lf 1777753) (lf 1777753)) (node (lf 3219847) (lf 130853024677926) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000343173) (lf 3440961) (lf 9002839860469435924516) (lf 10000343173)) (node (lf 99517413499013) (lf 109962102210632) (lf 99517413499013) (lf 99517413499013)) (node (lf 680003) (lf 783718699776720936) (lf 680003) (lf 680003)) (node (lf 1876131) (lf 7969741112153366380552) (lf 1876131) (lf 1876131))) (node (node (lf 2885804043) (lf 3285391) (lf 140753998577782) (lf 2885804043)) (node (lf 11745452171) (lf 6420241635954756255760) (lf 11745452171) (lf 11745452171)) (node (lf 110514274869385) (lf 8265006135112823734324) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742795) (lf 1153022669072302092) (lf 7315742795) (lf 7315742795))) (node (node (lf 114910844559501) (lf 83567984533528) (lf 114910844559501) (lf 114910844559501)) (node (lf 106114751766673) (lf 6641611576436974796824) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436448785) (lf 698140415546802196) (lf 5436448785) (lf 5436448785)) (node (lf 16577781975) (lf 108861718052886) (lf 16577781975) (lf 16577781975))) (node (node (lf 48932092846089) (lf 1008893184392585246) (lf 48932092846089) (lf 48932092846089)) (node (lf 31339638497305) (lf 900825489059938368) (lf 31339638497305) (lf 31339638497305)) (node (lf 119311441666201) (lf 1098986071620747332) (lf 119311441666201) (lf 119311441666201)) (node (lf 3195149) (lf 108863999754296) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2617368583) (lf 3342663) (lf 1044931881714122790) (lf 2617368583)) (node (lf 8486285992611741450374) (lf 117653516222499) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125357748953282) (lf 1008898681950863400) (lf 125357748953282) (lf 125357748953282)) (node (lf 7852630117) (lf 8707691939896383438856) (lf 7852630117) (lf 7852630117))) (node (node (lf 95118293049483) (lf 3383707) (lf 7674737355146901635140) (lf 95118293049483)) (node (lf 130304007577771) (lf 7896017190651223769104) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107668906121) (lf 1008911876090331200) (lf 128107668906121) (lf 128107668906121)) (node (lf 130307833233580) (lf 127552879132686) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 46732801122309) (lf 94568469520428) (lf 46732801122309) (lf 46732801122309)) (node (lf 64324987412501) (lf 8265006119719660945432) (lf 64324987412501) (lf 64324987412501)) (node (lf 48933972254741) (lf 1044920335768289302) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443449529) (lf 7674728322658879438870) (lf 16443449529) (lf 16443449529))) (node (node (lf 972878684850667668) (lf 810742501865848876) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 417835) (lf 6420223629252828135454) (lf 417835) (lf 417835)) (node (lf 1827027) (lf 792710509358055432) (lf 1827027) (lf 1827027)) (node (lf 3359007) (lf 17181474884) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375405) (lf 17181638744) (lf 77978150488493595035746308)) (node (lf 855771350710796430) (lf 864790095440904244) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12685058221) (lf 7084360459103108497438) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 91268592222216) (lf 1843297) (lf 1843297))) (node (node (lf 40133852274697) (lf 3211609) (lf 1153049059096592422) (lf 40133852274697)) (node (lf 97318121824393) (lf 8264825971336519286800) (lf 97318121824393) (lf 97318121824393)) (node (lf 127008023044231) (lf 963864884029259820) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986815079) (lf 9076770936559321677832) (lf 7986815079) (lf 7986815079))) (node (node (lf 96216999387271) (lf 900827137522073616) (lf 1153040265150922822) (lf 96216999387271)) (node (lf 1360147563759878182) (lf 864776900563173400) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 100344237589254090412032012) (lf 891797947497889800) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577896691) (lf 114359142055956) (lf 16577896691) (lf 16577896691))) (node (node (lf 2080563219) (lf 10469670979) (lf 2080563219) (lf 2080563219)) (node (lf 103915996881045) (lf 1008893188419354654) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610110881991) (lf 16509747227) (lf 122610110881991) (lf 122610110881991)) (node (lf 25636552814) (lf 130852890460196) (lf 25636552814) (lf 25636552814)))) (node (node (node (lf 1089541) (lf 3424567) (lf 7231871364596804927524) (lf 1089541)) (node (lf 55528894341157) (lf 105564055699520) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115691389105) (lf 963857187447865374) (lf 106115691389105) (lf 106115691389105)) (node (lf 1153045214564942032) (lf 7231862342004387381256) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 110511187435657) (lf 3539297) (lf 1044943977013116998) (lf 110511187435657)) (node (lf 8560081976655523119240) (lf 7379409277394614468624) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57730333745221) (lf 900815588623450158) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781927) (lf 130851279847436) (lf 16577781927) (lf 16577781927))) (node (node (lf 44531361898505) (lf 711652308504789016) (lf 44531361898505) (lf 44531361898505)) (node (lf 8781442908838841073806) (lf 6641584554839210524696) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071978771065159878) (lf 1098963530625744908) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 2007283) (lf 7674674278363839266836) (lf 2007283) (lf 2007283))) (node (node (lf 963857191877664902) (lf 900806791725080606) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1396180759429398566) (lf 864786796436258862) (lf 1396180759429398566) (lf 1396180759429398566)) (node (lf 53332287348809) (lf 108863463579718) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293443) (lf 12349472824) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074117765) (lf 3547567) (lf 8707745998485074772004) (lf 11074117765)) (node (lf 8412526040113757855906) (lf 963880284506996808) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1728707) (lf 7896017203845363302440) (lf 1728707) (lf 1728707)) (node (lf 1892515) (lf 828759097586679816) (lf 1892515) (lf 1892515))) (node (node (lf 11476787339) (lf 3539315) (lf 8707746009480191049784) (lf 11476787339)) (node (lf 24741897609229) (lf 7895981161854204739600) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107668906183) (lf 8265042163909842763828) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906726059) (lf 8707908114877520871436) (lf 15906726059) (lf 15906726059))) (node (node (lf 936845489248256136) (lf 107212584943640) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 797232803100295312) (lf 783709903683698712) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6510223377) (lf 96767426330644) (lf 6510223377) (lf 6510223377)) (node (lf 16577896633) (lf 129752439291926) (lf 16577896633) (lf 16577896633))) (node (node (lf 10330573028832560971784) (lf 878297596123529256) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953526453) (lf 1008911880117026880) (lf 12953526453) (lf 12953526453)) (node (lf 15101272217) (lf 1044943975603830854) (lf 15101272217) (lf 15101272217)) (node (lf 3244303) (lf 130854232637496) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9597689991) (lf 3539273) (lf 140749300875302) (lf 9597689991)) (node (lf 31338833174565) (lf 123151745450051) (lf 31338833174565) (lf 31338833174565)) (node (lf 125357547602052) (lf 7895990184446622285868) (lf 125357547602052) (lf 125357547602052)) (node (lf 7852564517) (lf 7674728314962298044424) (lf 7852564517) (lf 7852564517))) (node (node (lf 95118293049477) (lf 3506559) (lf 7969930296323065118788) (lf 95118293049477)) (node (lf 130304007577765) (lf 864770298930003984) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262138234951729288) (lf 109956800544840) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 909359) (lf 17181032462) (lf 909359) (lf 909359))) (node (node (lf 99516339626131) (lf 95667981148206) (lf 99516339626131) (lf 99516339626131)) (node (lf 64325255864341) (lf 8265042148516679974936) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762089264516544363790356) (lf 11007123492) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 15638143161) (lf 7969930271034297679894) (lf 15638143161) (lf 15638143161))) (node (node (lf 253979) (lf 94568939356204) (lf 253979) (lf 253979)) (node (lf 1548459) (lf 7895963155152276619294) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 81372987424776) (lf 1728667) (lf 1728667)) (node (lf 3490079) (lf 129755660517446) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335429) (lf 3506477) (lf 17181769832) (lf 1335429)) (node (lf 8191210140077751713934) (lf 98966985932852) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548461) (lf 7896017198347805163550) (lf 1548461) (lf 1548461)) (node (lf 193520556802128) (lf 108860778528776) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 79791760605864921497911300) (lf 3391835) (lf 891813893100847160) (lf 79791760605864921497911300)) (node (lf 128104447402121) (lf 810733704497758224) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933166964805) (lf 8265105209906579554348) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927751) (lf 9003074032256896827400) (lf 7449927751) (lf 7449927751))) (node (node (lf 11745239183) (lf 89619862028304) (lf 1153040265822011472) (lf 11745239183)) (node (lf 97318524510351) (lf 963856092365504536) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827939109294114897932) (lf 1098963530357309448) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577880243) (lf 130851816718356) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838725143) (lf 117660831678550) (lf 5838725143) (lf 5838725143)) (node (lf 9002857885867424759956) (lf 92369446338600) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116164759) (lf 747687708499165220) (lf 135804116164759) (lf 135804116164759)) (node (lf 25636552814) (lf 11812519974) (lf 25636552814) (lf 25636552814)))) (node (node (node (lf 4630585349) (lf 3391803) (lf 1153012775078117412) (lf 4630585349)) (node (lf 88255274378863047984037892) (lf 963875884313002048) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620231151800) (lf 8265105202209998159902) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 942181) (lf 8707601867903835865096) (lf 942181) (lf 942181))) (node (node (lf 7379382255801213173892) (lf 3309923) (lf 1071971072335528016) (lf 7379382255801213173892)) (node (lf 1400875) (lf 8264852992934283558928) (lf 1400875) (lf 1400875)) (node (lf 48933703852041) (lf 1008901980485681198) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047028777) (lf 8560027917512914272268) (lf 7047028777) (lf 7047028777))) (node (node (lf 1225023080250834952) (lf 878297595049787416) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 97318524526761) (lf 7895963151853741735960) (lf 97318524526761) (lf 97318524526761)) (node (lf 1071978771065127054) (lf 738675560569667598) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16443547829) (lf 1153035863748902932) (lf 16443547829) (lf 16443547829))) (node (node (lf 31337759301653) (lf 107212987531294) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362543157) (lf 963865988238589998) (lf 4362543157) (lf 4362543157)) (node (lf 53332287332377) (lf 1044936279022436408) (lf 53332287332377) (lf 53332287332377)) (node (lf 3449251) (lf 14496956504) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221798021) (lf 3260741) (lf 8707836070477622345764) (lf 13221798021)) (node (lf 1368103) (lf 5637767235) (lf 1368103) (lf 1368103)) (node (lf 46734412128261) (lf 8265006128515753967656) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990851) (lf 972874285662797832) (lf 1990851) (lf 1990851))) (node (node (lf 24740152582155) (lf 3309941) (lf 8560226100085774745656) (lf 24740152582155)) (node (lf 59926403915789) (lf 7379481334988652527632) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035269) (lf 963869282075836468) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742797) (lf 90169483231246) (lf 7315742797) (lf 7315742797))) (node (node (lf 12013707411) (lf 1008895936929988632) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 810731500911099928) (lf 1466419) (lf 1466419)) (node (lf 123159329702032) (lf 1044920335634071572) (lf 123159329702032) (lf 123159329702032)) (node (lf 16577798361) (lf 792724803948953622) (lf 16577798361) (lf 16577798361))) (node (node (lf 101715094462601) (lf 900812295390167080) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288604825) (lf 1008916278163537992) (lf 106115288604825) (lf 106115288604825)) (node (lf 761931) (lf 1044953871208480856) (lf 761931) (lf 761931)) (node (lf 3440913) (lf 108864805060676) (lf 3440913) (lf 3440913)))) (node (node (node (lf 10134610055) (lf 3391821) (lf 8560118003799113007142) (lf 10134610055)) (node (lf 57728185999399) (lf 1008923970718318659) (lf 57728185999399) (lf 57728185999399)) (node (lf 12027664485213765386246) (lf 810742496027377708) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16443580645) (lf 1153029265873731592) (lf 16443580645) (lf 16443580645))) (node (node (lf 774704907479523466) (lf 878285499884830736) (lf 8560262135479863541828) (lf 774704907479523466)) (node (lf 130303739076749) (lf 900799095949033488) (lf 130303739076749) (lf 130303739076749)) (node (lf 7181279307) (lf 117653516222540) (lf 7181279307) (lf 7181279307)) (node (lf 7449976937) (lf 1107982274886811662) (lf 7449976937) (lf 7449976937))) (node (node (lf 99516339626117) (lf 107214464581684) (lf 99516339626117) (lf 99516339626117)) (node (lf 93091568025198314593337380) (lf 963853888913047576) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 12348489755) (lf 1761367) (lf 1761367)) (node (lf 1108019664322756792) (lf 1153040261929697302) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1269899) (lf 1008900880973979692) (lf 1269899) (lf 1269899)) (node (lf 1564827) (lf 7084324430306089467934) (lf 1564827) (lf 1564827)) (node (lf 6510321749) (lf 7305577260705321746440) (lf 6510321749) (lf 6510321749)) (node (lf 3227941) (lf 17181491270) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335431) (lf 3506479) (lf 134156391448686) (lf 1335431)) (node (lf 417827) (lf 1008905283517022260) (lf 417827) (lf 417827)) (node (lf 12819226783) (lf 864777995511398430) (lf 12819226783) (lf 12819226783)) (node (lf 141302345490641) (lf 129751499767816) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 84122371432583) (lf 3539291) (lf 1062950678941237304) (lf 84122371432583)) (node (lf 101716168319113) (lf 85771571331088) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874311) (lf 810743596075876398) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040927463) (lf 81373255860236) (lf 16040927463) (lf 16040927463))) (node (node (lf 96217938911367) (lf 963849490866397200) (lf 8707908156658962727000) (lf 96217938911367)) (node (lf 131403519221927) (lf 6641539518842936737816) (lf 131403519221927) (lf 131403519221927)) (node (lf 14966988999) (lf 738675560435449868) (lf 14966988999) (lf 14966988999)) (node (lf 64329148440629) (lf 1153011674492731412) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 118208171548823) (lf 756694358199435294) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825524759) (lf 810742501396086828) (lf 3825524759) (lf 3825524759)) (node (lf 9076798002144061571222) (lf 972867689868099620) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17248821441) (lf 114360350015526) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2483200005) (lf 3522875) (lf 140749300858916) (lf 2483200005)) (node (lf 95119098552453) (lf 1008911876090257472) (lf 95119098552453) (lf 95119098552453)) (node (lf 1597507) (lf 774711500521963560) (lf 1597507) (lf 1597507)) (node (lf 1892581) (lf 6789149491433807593480) (lf 1892581) (lf 1892581))) (node (node (lf 7379454317793767399556) (lf 3211625) (lf 140751985311832) (lf 7379454317793767399556)) (node (lf 90068884478223274941366282) (lf 756683907336044560) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99135164195684672269221896) (lf 7379562419573154644020) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241481) (lf 936845488912203788) (lf 15638241481) (lf 15638241481))) (node (node (lf 114908697059465) (lf 864774695835664408) (lf 114908697059465) (lf 114908697059465)) (node (lf 97318524493969) (lf 7084324427007554584600) (lf 97318524493969) (lf 97318524493969)) (node (lf 5436448841) (lf 972862741193359374) (lf 5436448841) (lf 5436448841)) (node (lf 974963) (lf 91269531746326) (lf 974963) (lf 974963))) (node (node (lf 48932092846103) (lf 963857187447791646) (lf 48932092846103) (lf 48932092846103)) (node (lf 4362543129) (lf 98966516105268) (lf 4362543129) (lf 4362543129)) (node (lf 12691760790363645214744) (lf 936856485035114564) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3211529) (lf 16376004724) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1543577607) (lf 3211591) (lf 828759099599945766) (lf 1543577607)) (node (lf 127005338443943) (lf 117660831105100) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926681079912863791333380) (lf 8265042157312772997160) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 7305739390291907379208) (lf 7315726437) (lf 7315726437))) (node (node (lf 9887797105876965343236) (lf 3187075) (lf 1153049060304551992) (lf 9887797105876965343236)) (node (lf 11068532865973856059404) (lf 8264925050528321617936) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128106595131529) (lf 7896107289032050409536) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315497005) (lf 107761669537806) (lf 7315497005) (lf 7315497005))) (node (node (lf 7748434236364146507923) (lf 86871888125982) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1089970077883973778) (lf 7379562404179991855128) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1089988771729391762) (lf 10403102742) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 17248985305) (lf 1107982275423682582) (lf 17248985305) (lf 17248985305))) (node (node (lf 119307280490633) (lf 92369916166184) (lf 119307280490633) (lf 119307280490633)) (node (lf 864792845361676440) (lf 117658213859412) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1827037) (lf 1071984265065775208) (lf 1827037) (lf 1827037)) (node (lf 3277077) (lf 129755526299716) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355901063) (lf 3375445) (lf 1153022670817132582) (lf 13355901063)) (node (lf 57727112224777) (lf 6198790635077291409424) (lf 57727112224777) (lf 57727112224777)) (node (lf 14430052551) (lf 7379562415175108132908) (lf 14430052551) (lf 14430052551)) (node (lf 15906676933) (lf 9002902895471056437256) (lf 15906676933) (lf 15906676933))) (node (node (lf 17043571204107) (lf 756694357259911184) (lf 8707908145663846449220) (lf 17043571204107)) (node (lf 8707709976289488486540) (lf 1008885487811264528) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1663115) (lf 698136016694919176) (lf 1663115) (lf 1663115)) (node (lf 1657385143260479568) (lf 82473304375316) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 810731505810817156) (lf 107215269888064) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 99517816152213) (lf 774706007795662878) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426781003799) (lf 13288824902) (lf 65426781003799) (lf 65426781003799)) (node (lf 17248919773) (lf 11812503588) (lf 17248919773) (lf 17248919773))) (node (node (lf 990895282651873428) (lf 864786790262095907) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548349) (lf 7895981169550786134046) (lf 1548349) (lf 1548349)) (node (lf 15101304989) (lf 9002677715489687502856) (lf 15101304989) (lf 15101304989)) (node (lf 3162407) (lf 130855843250256) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90119) (lf 3457321) (lf 129756868477016) (lf 90119)) (node (lf 157232243359758) (lf 963877534318641198) (lf 157232243359758) (lf 157232243359758)) (node (lf 12953559213) (lf 783713202218582046) (lf 12953559213) (lf 12953559213)) (node (lf 1827031) (lf 8559964864919107715080) (lf 1827031) (lf 1827031))) (node (node (lf 22541129293831) (lf 3359063) (lf 8560262118987189125158) (lf 22541129293831)) (node (lf 92919941079177) (lf 684626313297985552) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503909063) (lf 900814488574951468) (lf 15503909063) (lf 15503909063)) (node (lf 9003074085041038983332) (lf 8560262102494514708488) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 87420906365067) (lf 864770297789153296) (lf 1153035867104346182) (lf 87420906365067)) (node (lf 61026049810471) (lf 774704908015599640) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162573) (lf 747682759421771784) (lf 59928820162573) (lf 59928820162573)) (node (lf 1990771) (lf 101165002326036) (lf 1990771) (lf 1990771))) (node (node (lf 2080579607) (lf 10469605443) (lf 2080579607) (lf 2080579607)) (node (lf 101716973625493) (lf 86871888199710) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104419007622332438) (lf 15972810779) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 140753864720572) (lf 118758262374436) (lf 140753864720572) (lf 140753864720572)))) (node (node (node (lf 1335443) (lf 3522869) (lf 17181884534) (lf 1335443)) (node (lf 1351717) (lf 900827140743299136) (lf 1351717) (lf 1351717)) (node (lf 175926223011896) (lf 7896107270340352737310) (lf 175926223011896) (lf 175926223011896)) (node (lf 9445746397716005191888) (lf 6125057697579801018376) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 110511187370117) (lf 3473761) (lf 891820490170613828) (lf 110511187370117)) (node (lf 128104984289417) (lf 6420178585559972954128) (lf 128104984289417) (lf 128104984289417)) (node (lf 48933703852101) (lf 7896071250339426730030) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911047) (lf 118756651761676) (lf 16040911047) (lf 16040911047))) (node (node (lf 1187857) (lf 85772108062744) (lf 1187857) (lf 1187857)) (node (lf 131404458745999) (lf 7895918115857467949080) (lf 131404458745999) (lf 131404458745999)) (node (lf 13624729743) (lf 972862741059141644) (lf 13624729743) (lf 13624729743)) (node (lf 13724904574675183108148) (lf 828759098391986196) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7895918115861830975622) (lf 810734798842003486) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7986372631) (lf 963864888726962220) (lf 7986372631) (lf 7986372631)) (node (lf 53332287348821) (lf 891803996086911014) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227907) (lf 134151559610406) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074084997) (lf 3473729) (lf 1153022670682914852) (lf 11074084997)) (node (lf 125906229502117) (lf 109956800512067) (lf 125906229502117) (lf 125906229502117)) (node (lf 1614019) (lf 7895990182247599030312) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 8560036922513145774088) (lf 1925351) (lf 1925351))) (node (node (lf 9597722763) (lf 3375473) (lf 7674728341350577111096) (lf 9597722763)) (node (lf 15772016811) (lf 6641602564839673528336) (lf 15772016811) (lf 15772016811)) (node (lf 119311039013063) (lf 900818886621462580) (lf 119311039013063) (lf 119311039013063)) (node (lf 7449960523) (lf 7969930265536739541004) (lf 7449960523) (lf 7449960523))) (node (node (lf 114910844559497) (lf 107212584878104) (lf 114910844559497) (lf 114910844559497)) (node (lf 106114751733905) (lf 7084333434206809341976) (lf 106114751733905) (lf 106114751733905)) (node (lf 6510223433) (lf 10403086356) (lf 6510223433) (lf 6510223433)) (node (lf 135805928259798) (lf 114359276273686) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10330428896601853558792) (lf 774711505823563816) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953443865) (lf 105563585871936) (lf 35737953443865) (lf 35737953443865)) (node (lf 14564384921) (lf 1107993270875504708) (lf 14564384921) (lf 14564384921)) (node (lf 3244301) (lf 114361557975096) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764852231) (lf 3375433) (lf 1071953479478394918) (lf 4764852231)) (node (lf 1035920284480454790) (lf 117658683621460) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 109964384813188) (lf 8265105207707556298792) (lf 109964384813188) (lf 109964384813188)) (node (lf 7315693637) (lf 9002839845076273135624) (lf 7315693637) (lf 7315693637))) (node (node (lf 86321394720901) (lf 3408255) (lf 7969885260326791331908) (lf 86321394720901)) (node (lf 130303739125901) (lf 8264952072126085890064) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262142083443769540) (lf 963875879145603136) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1957999) (lf 129751902421006) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840614172431630340) (lf 107213927710764) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33538930286629) (lf 900803493458673688) (lf 33538930286629) (lf 33538930286629)) (node (lf 64327403610133) (lf 1071941933532561430) (lf 64327403610133) (lf 64327403610133)) (node (lf 17248887001) (lf 8560172038198548529174) (lf 17248887001) (lf 17248887001))) (node (node (lf 7969822186296669536392) (lf 864785697394393132) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1414163271698956314) (lf 6641584558137745408030) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 1827019) (lf 7969624018563054534664) (lf 1827019) (lf 1827019)) (node (lf 3408159) (lf 114362497499206) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1106053) (lf 3391789) (lf 129757942218856) (lf 1106053)) (node (lf 999886538786652302) (lf 864790088998453300) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12685058205) (lf 7379508364282998194206) (lf 12685058205) (lf 12685058205)) (node (lf 1585320401323098192) (lf 11812274184) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 40134926082057) (lf 3277145) (lf 1153055656166457382) (lf 40134926082057)) (node (lf 128104984289447) (lf 711654512695427088) (lf 128104984289447) (lf 128104984289447)) (node (lf 8486466154191170060422) (lf 1008900880974053420) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274567) (lf 1153040260990173192) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731956871) (lf 89619861962768) (lf 1153055658313941062) (lf 9731956871)) (node (lf 1360147563759878158) (lf 900805697582202904) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 100344827885064449117683724) (lf 972852292208517128) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16443662547) (lf 118757188632596) (lf 16443662547) (lf 16443662547))) (node (node (lf 47830836371475) (lf 13087506516) (lf 47830836371475) (lf 47830836371475)) (node (lf 134702322458773) (lf 774711505353801768) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441649815) (lf 16510050422) (lf 119311441649815) (lf 119311441649815)) (node (lf 25636552814) (lf 134151425392676) (lf 25636552814) (lf 25636552814)))) (node (node (node (lf 872488965) (lf 3473719) (lf 7969741127546529169444) (lf 872488965)) (node (lf 55528357404677) (lf 105558753960000) (lf 55528357404677) (lf 55528357404677)) (node (lf 141300197744817) (lf 1008893184392658974) (lf 141300197744817) (lf 141300197744817)) (node (lf 1153045214564909264) (lf 7305649318299359805448) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 110512261177481) (lf 3162467) (lf 972891880533196880) (lf 110512261177481)) (node (lf 8560118005452542083208) (lf 711647911062257680) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 48933166948361) (lf 8265042160611307880494) (lf 48933166948361) (lf 48933166948361)) (node (lf 15503777959) (lf 134149814779916) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361882121) (lf 774702703288090648) (lf 44531361882121) (lf 44531361882121)) (node (lf 8781505959783715651726) (lf 7379454317788934766616) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 999913480043151502) (lf 1107970729880502284) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16443662517) (lf 7674737328758622568468) (lf 16443662517) (lf 16443662517))) (node (node (lf 963857191810515078) (lf 900827138461597726) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1396180759429398550) (lf 900815593455288366) (lf 1396180759429398550) (lf 1396180759429398550)) (node (lf 53332287348761) (lf 118759068229720) (lf 53332287348761) (lf 53332287348761)) (node (lf 3318163) (lf 13154779204) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221601413) (lf 3178821) (lf 1153029267752779812) (lf 13221601413)) (node (lf 8412490009117514285188) (lf 1008916274136809539) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 8264952085320225423400) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 882802293115224072) (lf 1990891) (lf 1990891))) (node (node (lf 13624270987) (lf 3178869) (lf 1153029269094957112) (lf 13624270987)) (node (lf 59926403964965) (lf 8264916043329066860560) (lf 59926403964965) (lf 59926403964965)) (node (lf 119310502125705) (lf 98961684267060) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943819) (lf 81373390077966) (lf 16040943819) (lf 16040943819))) (node (node (lf 936845489248239752) (lf 963853888912908312) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 864788446912544912) (lf 7895990173451506008088) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101206729) (lf 828747553519894548) (lf 15101206729) (lf 15101206729)) (node (lf 17249001705) (lf 130851950936086) (lf 17249001705) (lf 17249001705))) (node (node (lf 84122774184073) (lf 810740302842593320) (lf 84122774184073) (lf 84122774184073)) (node (lf 101716973658265) (lf 109961632383048) (lf 101716973658265) (lf 101716973658265)) (node (lf 14564270233) (lf 1071965573368102982) (lf 14564270233) (lf 14564270233)) (node (lf 3293455) (lf 134152767569976) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10134560903) (lf 3195211) (lf 7231952430489609371686) (lf 10134560903)) (node (lf 22542605918217) (lf 123158389325908) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630279) (lf 8264925065921484406828) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 7969876220142187741192) (lf 6778560549) (lf 6778560549))) (node (node (lf 6346382602072256233604) (lf 3539327) (lf 8560226106682844512324) (lf 6346382602072256233604)) (node (lf 103915728511117) (lf 7896071233846752313360) (lf 103915728511117) (lf 103915728511117)) (node (lf 8560262142083443769480) (lf 963880277192048712) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943791) (lf 792724803412082702) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321931657349) (lf 107214061928494) (lf 86321931657349) (lf 86321931657349)) (node (lf 64325524299797) (lf 83568521478168) (lf 64325524299797) (lf 64325524299797)) (node (lf 102762974726248130400632852) (lf 11141341222) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153056760913527000) (lf 8560226081394077073430) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 1286299) (lf 107213927055404) (lf 1286299) (lf 1286299)) (node (lf 1548443) (lf 8264898036627138740254) (lf 1548443) (lf 1548443)) (node (lf 1663131) (lf 6051198663690790535176) (lf 1663131) (lf 1663131)) (node (lf 3522847) (lf 130855172161606) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597573) (lf 3359023) (lf 130857722298476) (lf 1597573)) (node (lf 303139) (lf 98961684193332) (lf 303139) (lf 303139)) (node (lf 1548445) (lf 8264952079822667284510) (lf 1548445) (lf 1548445)) (node (lf 193520556769360) (lf 114358336749576) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 79791760605869319544422404) (lf 3440987) (lf 936849889374634040) (lf 79791760605869319544422404)) (node (lf 101716705222821) (lf 864776900026302480) (lf 101716705222821) (lf 101716705222821)) (node (lf 57729259987013) (lf 7084360467899201519662) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927719) (lf 1153055654153191432) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938911371) (lf 79170474893328) (lf 8707908152260916215888) (lf 96217938911371)) (node (lf 131403519221931) (lf 1008892088639291416) (lf 131403519221931) (lf 131403519221931)) (node (lf 14027415751) (lf 1107970729612066824) (lf 14027415751) (lf 14027415751)) (node (lf 16309182643) (lf 134150351650836) (lf 16309182643) (lf 16309182643))) (node (node (lf 87421443301523) (lf 123156242333792) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002839869819446395028) (lf 963862689703706664) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 828752501791981604) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105569) (lf 101166210285606) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1409392645) (lf 3440955) (lf 828759099465728036) (lf 1409392645)) (node (lf 88255274414891845003001860) (lf 963875879145463872) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1153027620231151792) (lf 6420241649148895789096) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 942183) (lf 9002749773083725561864) (lf 942183) (lf 942183))) (node (node (lf 7379454313395251101828) (lf 3342691) (lf 140751448440912) (lf 7379454313395251101828)) (node (lf 3154485291) (lf 6420223621556246741008) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874249) (lf 963865983540953134) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282128667113555558440) (lf 6789149493632830849036) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 97316511015053) (lf 810737553325326360) (lf 97316511015053) (lf 97316511015053)) (node (lf 106114751783085) (lf 8264898033328603856920) (lf 106114751783085) (lf 106114751783085)) (node (lf 1071978770662473870) (lf 96767426281486) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16443547829) (lf 8707836061681529323540) (lf 16443547829) (lf 16443547829))) (node (node (lf 48929945346069) (lf 89620801552414) (lf 48929945346069) (lf 48929945346069)) (node (lf 3825639465) (lf 1008901984512376878) (lf 3825639465) (lf 3825639465)) (node (lf 48933972287513) (lf 1071957876786708536) (lf 48933972287513) (lf 48933972287513)) (node (lf 3482023) (lf 15570698344) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7231862348606289805445) (lf 3293509) (lf 1153040262869221412) (lf 7231862348606289805445)) (node (lf 3154452519) (lf 13086916684) (lf 3154452519) (lf 3154452519)) (node (lf 55530505150469) (lf 900812289551695912) (lf 55530505150469) (lf 55530505150469)) (node (lf 1990819) (lf 1044931879700856840) (lf 1990819) (lf 1990819))) (node (node (lf 42332338626565) (lf 3342709) (lf 8707800052675719594040) (lf 42332338626565)) (node (lf 11068316684945203691532) (lf 783705505100316688) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912455598217) (lf 8265105214304626065460) (lf 114912455598217) (lf 114912455598217)) (node (lf 59930564993069) (lf 91268994875406) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 14161191059) (lf 1008889885857701912) (lf 14161191059) (lf 14161191059)) (node (lf 434227) (lf 810731501447970840) (lf 434227) (lf 434227)) (node (lf 5839167571) (lf 1098963531162615828) (lf 5839167571) (lf 5839167571)) (node (lf 16577798329) (lf 828759098526203926) (lf 16577798329) (lf 16577798329))) (node (node (lf 119307280507017) (lf 900812289283219496) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953526441) (lf 10469670988) (lf 12953526441) (lf 12953526441)) (node (lf 680011) (lf 1071975468972752984) (lf 680011) (lf 680011)) (node (lf 3457297) (lf 114362363281476) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208351879) (lf 3440973) (lf 8707691956389057855526) (lf 11208351879)) (node (lf 57727112241161) (lf 1008923977362178134) (lf 57727112241161) (lf 57727112241161)) (node (lf 12027736542807803314182) (lf 810742496564248620) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638241477) (lf 7674737322161552801800) (lf 15638241477) (lf 15638241477))) (node (node (lf 774704907278172292) (lf 89620667826192) (lf 8707836088069808390212) (lf 774704907278172292)) (node (lf 6936768500368374268044) (lf 8265042144118633463824) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5167996939) (lf 1008923970718318668) (lf 5167996939) (lf 5167996939)) (node (lf 7449976913) (lf 7674674275065304383502) (lf 7449976913) (lf 7449976913))) (node (node (lf 6641530511650192507012) (lf 105563585773603) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93091568025198314593337364) (lf 1008889885857841176) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254343) (lf 12349300792) (lf 65426915254343) (lf 65426915254343)) (node (lf 1153056760108089528) (lf 8707908120375079010326) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 121506572181645) (lf 1008913530458210348) (lf 121506572181645) (lf 121506572181645)) (node (lf 1466539) (lf 7379472335485979164702) (lf 1466539) (lf 1466539)) (node (lf 6510321741) (lf 7674512142180183867400) (lf 6510321741) (lf 6510321741)) (node (lf 3260709) (lf 118761215164496) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597575) (lf 3375413) (lf 135255903092846) (lf 1597575)) (node (lf 1351843) (lf 1008905279020490804) (lf 1351843) (lf 1351843)) (node (lf 105565935485086) (lf 7896071241543333707806) (lf 105565935485086) (lf 105565935485086)) (node (lf 123709890961617) (lf 130851011411976) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 110510650499207) (lf 3318163) (lf 1071957878195994680) (lf 110510650499207)) (node (lf 128105521160357) (lf 963856091828633616) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535120453641) (lf 7896017207143898185774) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577798375) (lf 11812306956) (lf 16577798375) (lf 16577798375))) (node (node (lf 10671480967) (lf 1008895936393117712) (lf 9003074076237361938520) (lf 10671480967)) (node (lf 105015240155279) (lf 7084261376612771282968) (lf 105015240155279) (lf 105015240155279)) (node (lf 16040730823) (lf 96767426265100) (lf 16040730823) (lf 16040730823)) (node (lf 64328208916533) (lf 792724803814735892) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 118207768879239) (lf 774708756708950046) (lf 118207768879239) (lf 118207768879239)) (node (lf 7986421799) (lf 864785696924631084) (lf 7986421799) (lf 7986421799)) (node (lf 9076770979996205891734) (lf 1044925283906158628) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3162371) (lf 118758396592166) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 7231952429390097743908) (lf 4630683653)) (node (lf 125905692598437) (lf 1008913531800387648) (lf 125905692598437) (lf 125905692598437)) (node (lf 565315) (lf 8264916056523206393896) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 7231871349203642138632) (lf 1925349) (lf 1925349))) (node (node (lf 1138699) (lf 3309929) (lf 140753327489132) (lf 1138699)) (node (lf 11745468587) (lf 756683907872915472) (lf 11745468587) (lf 11745468587)) (node (lf 114912455614661) (lf 864790089602433076) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241449) (lf 972874285931233292) (lf 15638241449) (lf 15638241449))) (node (node (lf 114910844559503) (lf 878307490654584856) (lf 114910844559503) (lf 114910844559503)) (node (lf 106114751783057) (lf 774702703892070424) (lf 106114751783057) (lf 106114751783057)) (node (lf 44535388905489) (lf 1044920335231418382) (lf 44535388905489) (lf 44535388905489)) (node (lf 7986798679) (lf 11812388886) (lf 7986798679) (lf 7986798679))) (node (node (lf 31337759285257) (lf 963877533244899358) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825541145) (lf 98966516170804) (lf 3825541145) (lf 3825541145)) (node (lf 15101272279) (lf 972885277557686299) (lf 15101272279) (lf 15101272279)) (node (lf 3260681) (lf 16510222454) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2617319431) (lf 3227975) (lf 882802295128490022) (lf 2617319431)) (node (lf 127005338427527) (lf 123156241842252) (lf 127005338427527) (lf 127005338427527)) (node (lf 97926681115941660810297348) (lf 92364614500392) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 7674674271766769500168) (lf 7852597349) (lf 7852597349))) (node (node (lf 81000834017446539126980612) (lf 3219847) (lf 1153051259327840312) (lf 81000834017446539126980612)) (node (lf 11068532865973856010252) (lf 7084360451406527102992) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128107668971721) (lf 8265042170506912530496) (lf 128107668971721) (lf 128107668971721)) (node (lf 13429720636300764741676) (lf 108861181181966) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1220629) (lf 92369916756008) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 864774696439644184) (lf 1482805) (lf 1482805)) (node (lf 64327403610195) (lf 738675561106538518) (lf 64327403610195) (lf 64327403610195)) (node (lf 17248985273) (lf 140749300744214) (lf 17248985273) (lf 17248985273))) (node (node (lf 119309428007049) (lf 1008898686447255592) (lf 119309428007049) (lf 119309428007049)) (node (lf 499763) (lf 123155772080212) (lf 499763) (lf 499763)) (node (lf 1810643) (lf 1108013062084804712) (lf 1810643) (lf 1810643)) (node (lf 3375385) (lf 130855037943876) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13356032135) (lf 3391829) (lf 1153029267886997542) (lf 13356032135)) (node (lf 57728185999369) (lf 6346364587667236257808) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503794375) (lf 864785691555921964) (lf 15503794375) (lf 15503794375)) (node (lf 15906676901) (lf 9076689871766028861448) (lf 15906676901) (lf 15906676901))) (node (node (lf 17043571204103) (lf 783705503086960656) (lf 1153051260133146692) (lf 17043571204103)) (node (lf 8707709974640019669132) (lf 1008885487811330064) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551710789) (lf 698139315229851656) (lf 59928551710789) (lf 59928551710789)) (node (lf 202317522370664) (lf 7674521155976508391444) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 810733704834072708) (lf 109962102800456) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 134702322573477) (lf 783713207050420254) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426780905495) (lf 13959913552) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248919741) (lf 101166076067876) (lf 17248919741) (lf 17248919741))) (node (node (lf 990895282651873420) (lf 864786796906020910) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362575925) (lf 8264916051025648255006) (lf 4362575925) (lf 4362575925)) (node (lf 1810589) (lf 82472499068936) (lf 1810589) (lf 1810589)) (node (lf 3227943) (lf 134154378182736) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 286727) (lf 3309867) (lf 134154915053656) (lf 286727)) (node (lf 1288046537603203086) (lf 1008901984982138926) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 12953559197) (lf 7895990176750040891422) (lf 12953559197) (lf 12953559197)) (node (lf 14967038111) (lf 1153003977105915912) (lf 14967038111) (lf 14967038111))) (node (node (lf 40133315338247) (lf 3424599) (lf 8707836071577133973542) (lf 40133315338247)) (node (lf 128104447402149) (lf 684626313834856464) (lf 128104447402149) (lf 128104447402149)) (node (lf 14430036103) (lf 8265042159511796252716) (lf 14430036103) (lf 14430036103)) (node (lf 1892455) (lf 8707836055084459556872) (lf 1892455) (lf 1892455))) (node (node (lf 9731956875) (lf 878307490117713936) (lf 8560262136579375169606) (lf 9731956875)) (node (lf 61026049777679) (lf 783712107270357016) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 828747552714588168) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986913395) (lf 107762072190996) (lf 7986913395) (lf 7986913395))) (node (node (lf 47830836387863) (lf 13087506508) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702591025317) (lf 86871888265246) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748167) (lf 15973179502) (lf 119311441748167) (lf 119311441748167)) (node (lf 140753327849660) (lf 127554355527716) (lf 140753327849660) (lf 140753327849660)))) (node (node (node (lf 1597587) (lf 3359031) (lf 792724804888477732) (lf 1597587)) (node (lf 29140078370853) (lf 105564055633984) (lf 29140078370853) (lf 29140078370853)) (node (lf 21475369020) (lf 8265042151815214858270) (lf 21475369020) (lf 21475369020)) (node (lf 1013431976714764496) (lf 792723703497785352) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 110512261111941) (lf 3490145) (lf 1044942877501489220) (lf 110512261111941)) (node (lf 6789194545579406164104) (lf 6641539514444890226704) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57729796874309) (lf 8265006131814288850990) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 127552744914956) (lf 16040911015) (lf 16040911015))) (node (node (lf 9346855575561) (lf 107212853936152) (lf 9346855575561) (lf 9346855575561)) (node (lf 7010555477762724118670) (lf 8264852997332330070040) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14966907023) (lf 1044920335097200652) (lf 14966907023) (lf 14966907023)) (node (lf 13724904574675183108148) (lf 972874286468104212) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 963857191877664914) (lf 864780749256523806) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 7986274327) (lf 1008900885000749100) (lf 7986274327) (lf 7986274327)) (node (lf 48934106603593) (lf 972868789379727398) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260675) (lf 135251071254566) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221568645) (lf 3506497) (lf 7305793448880598712356) (lf 13221568645)) (node (lf 125905692565637) (lf 109964249694280) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630403) (lf 8264925063722461151272) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 9002758780282980319240) (lf 1990887) (lf 1990887))) (node (node (lf 11476770955) (lf 3457393) (lf 7969876246530466807864) (lf 11476770955)) (node (lf 8633859947400709554314) (lf 7084324422609508073488) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035271) (lf 900818887158333492) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040960235) (lf 1153035863212032012) (lf 16040960235) (lf 16040960235))) (node (node (lf 792713258540826760) (lf 89620398899224) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 7084346957107568115856) (lf 7379481339386699038744) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 53331750363153) (lf 738675560972320788) (lf 53331750363153) (lf 53331750363153)) (node (lf 17249001717) (lf 118757322850326) (lf 17249001717) (lf 17249001717))) (node (node (lf 10330573028832560988180) (lf 774711499381112872) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 11511056563710483300376) (lf 105563585937472) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 15101272265) (lf 140750642249755) (lf 15101272265) (lf 15101272265)) (node (lf 3162383) (lf 118759604551736) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4764917767) (lf 3424585) (lf 1098975077242667046) (lf 4764917767)) (node (lf 1035923583015338118) (lf 117653516222531) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1026930679425286276) (lf 6641611587432091074604) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693605) (lf 1153022668803866632) (lf 7315693605) (lf 7315693605))) (node (node (lf 95117487743109) (lf 3441023) (lf 8560181070686570725444) (lf 95117487743109)) (node (lf 103915728511141) (lf 7379562399781945344016) (lf 103915728511141) (lf 103915728511141)) (node (lf 7969930299079227113608) (lf 1008911876090396736) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 909419) (lf 130851414065166) (lf 909419) (lf 909419))) (node (node (lf 86321931657363) (lf 95667980976163) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339638464533) (lf 900803493995544600) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135043605) (lf 1098963531296833558) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248886969) (lf 8707745990788493377558) (lf 17248886969) (lf 17248886969))) (node (node (lf 972878684850667656) (lf 864785690951942188) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564861) (lf 7084306415907579953182) (lf 1564861) (lf 1564861)) (node (lf 1826971) (lf 78074452492296) (lf 1826971) (lf 1826971)) (node (lf 3440927) (lf 118760544075846) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138821) (lf 3440941) (lf 130857453863016) (lf 1138821)) (node (lf 999903581552459926) (lf 900818892459933748) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1548469) (lf 810734799445983262) (lf 1548469) (lf 1548469)) (node (lf 1585320401323098192) (lf 101164197019656) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 79790579942186610048679940) (lf 3293529) (lf 1153056755678101542) (lf 79790579942186610048679940)) (node (lf 101716168335497) (lf 774704907478728720) (lf 101716168335497) (lf 101716168335497)) (node (lf 1646665) (lf 963864884029325356) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 8707908112678497615880) (lf 7047274535) (lf 7047274535))) (node (node (lf 96217938927759) (lf 79169938022416) (lf 8560262142076933308496) (lf 96217938927759)) (node (lf 1360147563759845390) (lf 85772108136472) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 100344827939109294114947084) (lf 972862740790706184) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16443662515) (lf 127553281785876) (lf 16443662515) (lf 16443662515))) (node (node (lf 2080563207) (lf 117658213859363) (lf 2080563207) (lf 2080563207)) (node (lf 6936804533563976614036) (lf 783718704608559144) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116164807) (lf 2097179) (lf 135804116164807) (lf 135804116164807)) (node (lf 3129462) (lf 135250937036836) (lf 3129462) (lf 3129462)))) (node (node (node (lf 1409359877) (lf 3277113) (lf 8560036937906308562980) (lf 1409359877)) (node (lf 88253503491431971867082756) (lf 107215269298240) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197695665) (lf 963857187447930910) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214430691536) (lf 7969732104954111623176) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 110512261243017) (lf 3195235) (lf 1044949474571255888) (lf 110512261243017)) (node (lf 8560118009301034123400) (lf 711647911599128592) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729259970569) (lf 95663149383726) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 135249326424076) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1225023080250851340) (lf 783709901133471768) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 8781505959783715618958) (lf 756688305382555672) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071971074081079438) (lf 698139315632504846) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2007269) (lf 8560181044298291658772) (lf 2007269) (lf 2007269))) (node (node (lf 1253401) (lf 89620801486878) (lf 1253401) (lf 1253401)) (node (lf 1396180759026647062) (lf 95667981221934) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 48934106505241) (lf 882806692436803640) (lf 48934106505241) (lf 48934106505241)) (node (lf 3326211) (lf 13288996934) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074183301) (lf 3195205) (lf 1153030367264423972) (lf 11074183301)) (node (lf 8412526037914533249156) (lf 1008916280780783688) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 46734412161093) (lf 7379562412976084877352) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925315) (lf 891809492369981448) (lf 1925315) (lf 1925315))) (node (node (lf 7453250302387237781643) (lf 3195253) (lf 1153030368606601272) (lf 7453250302387237781643)) (node (lf 33538124849165) (lf 6641611572038928285712) (lf 33538124849165) (lf 33538124849165)) (node (lf 128106595147913) (lf 963869282075770932) (lf 128106595147913) (lf 128106595147913)) (node (lf 1071986469458493610) (lf 82472901722126) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1543675923) (lf 963877532842246168) (lf 1543675923) (lf 1543675923)) (node (lf 864788446912512144) (lf 8264925054926368129048) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14027399313) (lf 882790749048438804) (lf 14027399313) (lf 14027399313)) (node (lf 17249001689) (lf 135249997512726) (lf 17249001689) (lf 17249001689))) (node (node (lf 101715094462613) (lf 864783498371137576) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416622761) (lf 109961632448584) (lf 12416622761) (lf 12416622761)) (node (lf 1008925627905540248) (lf 140750776483867) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3326223) (lf 135252279214136) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11208302727) (lf 3293515) (lf 7674674288259443916838) (lf 11208302727)) (node (lf 57727112241189) (lf 1008923970718318627) (lf 57727112241189) (lf 57727112241189)) (node (lf 56630687899719) (lf 7084360466799689891884) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598678076773038304034852) (lf 8560172030501967134728) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 702640716170477700) (lf 117660831105059) (lf 8707800059272789360708) (lf 702640716170477700)) (node (lf 130304812916909) (lf 8265006115321614434320) (lf 130304812916909) (lf 130304812916909)) (node (lf 8560262142083443753096) (lf 1008916274136907848) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911023) (lf 882802293517877262) (lf 16040911023) (lf 16040911023))) (node (node (lf 99516339658901) (lf 98966986522676) (lf 99516339658901) (lf 99516339658901)) (node (lf 64324987297813) (lf 963853888912982040) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726246480931749908) (lf 1441819) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1153056760913526968) (lf 1153035863883120662) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 1302683) (lf 963877534184423468) (lf 1302683) (lf 1302683)) (node (lf 1564851) (lf 6420241643651337650206) (lf 1564851) (lf 1564851)) (node (lf 999920077649821850) (lf 6789068426640514777096) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3178789) (lf 134153707094086) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138823) (lf 3408175) (lf 135255768875116) (lf 1138823)) (node (lf 319523) (lf 963869282075697204) (lf 319523) (lf 319523)) (node (lf 12953575599) (lf 7379562407478526738462) (lf 12953575599) (lf 12953575599)) (node (lf 123710025179345) (lf 118756383326216) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 79791760605869320014209030) (lf 3473755) (lf 972878686393663544) (lf 79791760605869320014209030)) (node (lf 97318121808009) (lf 900805697045331984) (lf 97318121808009) (lf 97318121808009)) (node (lf 40136939708425) (lf 7379508373079091216430) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798663) (lf 78074720927756) (lf 7986798663) (lf 7986798663))) (node (node (lf 10671480971) (lf 107212048072720) (lf 1153051260938453072) (lf 10671480971)) (node (lf 105015240155303) (lf 6346391613663047041048) (lf 105015240155303) (lf 105015240155303)) (node (lf 16040730827) (lf 698139315498287116) (lf 16040730827) (lf 16040730827)) (node (lf 1108019665060905138) (lf 135249863294996) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 118207768879251) (lf 123155772080195) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857884217955877012) (lf 1008898685977493544) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571270) (lf 882795697320525860) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105537) (lf 107763280150566) (lf 2105537) (lf 2105537)))) (node (node (node (lf 2483134469) (lf 3473723) (lf 972874287541846052) (lf 2483134469)) (node (lf 88255274414894044026257412) (lf 963877535526600768) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1153027620231119024) (lf 7379472340983537303592) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 942187) (lf 1153011673687425032) (lf 942187) (lf 942187))) (node (node (lf 7379454317793297612932) (lf 3539301) (lf 1062968271127281752) (lf 7379454317793297612932)) (node (lf 3020251147) (lf 6641584550441164013584) (lf 3020251147) (lf 3020251147)) (node (lf 57730333745161) (lf 1008901980485746734) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257865) (lf 1153012773467504652) (lf 15638257865) (lf 15638257865))) (node (node (lf 114908697059469) (lf 864774695634100248) (lf 114908697059469) (lf 114908697059469)) (node (lf 97318524526737) (lf 6420241640352802766872) (lf 97318524526737) (lf 97318524526737)) (node (lf 1712209) (lf 828747553117241358) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 8707908119275567382548) (lf 2023543) (lf 2023543))) (node (node (lf 31337759301641) (lf 86867056287774) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825639449) (lf 864790094971142196) (lf 3825639449) (lf 3825639449)) (node (lf 53332287234073) (lf 891820488761327684) (lf 53332287234073) (lf 53332287234073)) (node (lf 3547567) (lf 15839133804) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3342661) (lf 8707908128071660404772) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 117658683621452) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 55531042021381) (lf 900812290088566824) (lf 55531042021381) (lf 55531042021381)) (node (lf 8929278100447367282850) (lf 140749300629512) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42334217707533) (lf 3252619) (lf 1153035866164822072) (lf 42334217707533)) (node (lf 11068532865973856059428) (lf 783705505637187600) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107668906181) (lf 900825483691229248) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315693645) (lf 11812323342) (lf 7315693645) (lf 7315693645))) (node (node (lf 12013723795) (lf 1008913529116033048) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 7896017195049270280216) (lf 12148170899) (lf 12148170899)) (node (lf 16309215443) (lf 1107970730417373204) (lf 16309215443) (lf 16309215443)) (node (lf 16577667257) (lf 882802294054748182) (lf 16577667257) (lf 16577667257))) (node (node (lf 119309428007063) (lf 900827139132686376) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953526425) (lf 117658213859404) (lf 12953526425) (lf 12953526425)) (node (lf 614427) (lf 1098997066737025112) (lf 614427) (lf 614427)) (node (lf 3522833) (lf 118760409858116) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355835527) (lf 3457357) (lf 8781478932684030279718) (lf 13355835527)) (node (lf 31338833158153) (lf 702645114417381392) (lf 31338833158153) (lf 31338833158153)) (node (lf 98531217821732469624815622) (lf 7896017206044386557996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241445) (lf 7969885227341442498568) (lf 15638241445) (lf 15638241445))) (node (node (lf 774704907479523460) (lf 85771571191824) (lf 9002983993249698086980) (lf 774704907479523460)) (node (lf 8707709976289488486564) (lf 79170474967056) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12175328511995280900106) (lf 1008923970718318676) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7449944145) (lf 8707836058382994440206) (lf 7449944145) (lf 7449944145))) (node (node (lf 702645114753925252) (lf 105564056289344) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 101716973740197) (lf 8265105198911463276568) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106488855) (lf 13153894427) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153055660596461752) (lf 1153049058022850582) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 846763051944411276) (lf 810743593928343587) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1466523) (lf 774706002426953758) (lf 1466523) (lf 1466523)) (node (lf 6241820749) (lf 8559955857719852957704) (lf 6241820749) (lf 6241820749)) (node (lf 3309861) (lf 127557308317776) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204363) (lf 3391797) (lf 17181818990) (lf 1204363)) (node (lf 1368227) (lf 1008913530995081268) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 8265006123018195828766) (lf 1581121) (lf 1581121)) (node (lf 141302345474265) (lf 134149546344456) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 92919001325703) (lf 3375457) (lf 1098979475960266808) (lf 92919001325703)) (node (lf 128104447385737) (lf 1008892088102420496) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333745223) (lf 8264952088618760306734) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257863) (lf 101164465455116) (lf 15638257863) (lf 15638257863))) (node (node (lf 11745222791) (lf 1008885487811190800) (lf 1153051261475323992) (lf 11745222791)) (node (lf 131404458762415) (lf 7379409281792660979736) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027382927) (lf 828747552983023628) (lf 14027382927) (lf 14027382927)) (node (lf 1675403390463279188) (lf 7231871355800711905300) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 118208171532435) (lf 783715955963707422) (lf 118208171532435) (lf 118208171532435)) (node (lf 7986421783) (lf 900814493943660588) (lf 7986421783) (lf 7986421783)) (node (lf 9076798002144061472918) (lf 1071946881670430756) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3187075) (lf 127554489745446) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630814725) (lf 3375425) (lf 7969822192339821985828) (lf 4630814725)) (node (lf 99517145063557) (lf 109956263641155) (lf 99517145063557) (lf 99517145063557)) (node (lf 581699) (lf 6641611585233067819048) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 7305658325498614562824) (lf 1990885) (lf 1990885))) (node (node (lf 1006739467) (lf 3342697) (lf 140753461706862) (lf 1006739467)) (node (lf 11611234443) (lf 7895963147455695224848) (lf 11611234443) (lf 11611234443)) (node (lf 119310502125765) (lf 864790090139303988) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638012073) (lf 140749300662284) (lf 15638012073) (lf 15638012073))) (node (node (lf 97316510998665) (lf 900803493190197272) (lf 97316510998665) (lf 97316510998665)) (node (lf 106114751766697) (lf 7895981166252251250712) (lf 106114751766697) (lf 106114751766697)) (node (lf 6510223437) (lf 1071941932995690510) (lf 6510223437) (lf 6510223437)) (node (lf 974935) (lf 101165136543766) (lf 974935) (lf 974935))) (node (node (lf 48929945329673) (lf 1008893184392323102) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953542185) (lf 963869286773473332) (lf 35737953542185) (lf 35737953542185)) (node (lf 123709622509721) (lf 972885282054144068) (lf 123709622509721) (lf 123709622509721)) (node (lf 3293449) (lf 2097328) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764803079) (lf 3260743) (lf 936845490657034278) (lf 4764803079)) (node (lf 783718705347707014) (lf 123151745384515) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 97926681115943859833552900) (lf 1008898681950797864) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 7969822176946659196936) (lf 7047258181) (lf 7047258181))) (node (node (lf 86321394720907) (lf 3416479) (lf 1153052358839484472) (lf 86321394720907)) (node (lf 97318390292645) (lf 7379508356586416799760) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311039013001) (lf 105558754033728) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906726061) (lf 114358739402766) (lf 15906726061) (lf 15906726061))) (node (node (lf 46732801122323) (lf 107213659275304) (lf 46732801122323) (lf 46732801122323)) (node (lf 31339638579237) (lf 864774696976515096) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135158341) (lf 882790749182656534) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443580633) (lf 7305739397988488773654) (lf 16443580633) (lf 16443580633))) (node (node (lf 828746454143238280) (lf 1008913530189774888) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499755) (lf 1008923974744932438) (lf 499755) (lf 499755)) (node (lf 1810635) (lf 1108016360619688046) (lf 1810635) (lf 1810635)) (node (lf 3424537) (lf 134153572876356) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7305658333200028598407) (lf 3424597) (lf 1153030367398641702) (lf 7305658333200028598407)) (node (lf 10920724715757726105608) (lf 6420151563962208682000) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 13490512007) (lf 864785692092792876) (lf 13490512007) (lf 13490512007)) (node (lf 16443547845) (lf 7969930263337716285448) (lf 16443547845) (lf 16443547845))) (node (node (lf 25840603766799) (lf 783715955024183312) (lf 1153055658179723332) (lf 25840603766799)) (node (lf 8707709976289488437388) (lf 8265105194513416765456) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 42336231399437) (lf 698140414741495816) (lf 42336231399437) (lf 42336231399437)) (node (lf 202317522370640) (lf 90169885884436) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 810733705035423876) (lf 109961632350275) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 134702322573461) (lf 810734804814692382) (lf 134702322573461) (lf 134702322573461)) (node (lf 12618104419557713788998) (lf 14496784472) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16443613373) (lf 107763145932836) (lf 16443613373) (lf 16443613373))) (node (node (lf 8117414155484147122316) (lf 900827139535339566) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362575917) (lf 6641611579735509680158) (lf 4362575917) (lf 4362575917)) (node (lf 15101321431) (lf 7231799291609604079624) (lf 15101321431) (lf 15101321431)) (node (lf 3309863) (lf 135253889826896) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 548871) (lf 3326251) (lf 135254426697816) (lf 548871)) (node (lf 105014031999119) (lf 1008913530592428078) (lf 105014031999119) (lf 105014031999119)) (node (lf 1581245) (lf 8264925058224903012382) (lf 1581245) (lf 1581245)) (node (lf 1826975) (lf 90169080578056) (lf 1826975) (lf 1826975))) (node (node (lf 22541666230281) (lf 3490135) (lf 1153040263003439142) (lf 22541666230281)) (node (lf 101716705222823) (lf 7895891089861657165840) (lf 101716705222823) (lf 101716705222823)) (node (lf 15503777927) (lf 94563637755948) (lf 15503777927) (lf 15503777927)) (node (lf 7449944167) (lf 9002983960264349253640) (lf 7449944167) (lf 7449944167))) (node (node (lf 87420906365063) (lf 900799095143686160) (lf 8707836089169320017990) (lf 87420906365063)) (node (lf 1360112928808026126) (lf 810733705034629144) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 100344827939109294114947140) (lf 882790748243132424) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13651122103080490516530) (lf 108861583835156) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 5838675991) (lf 10940022868) (lf 5838675991) (lf 5838675991)) (node (lf 134702591025301) (lf 963857192145567774) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748119) (lf 16375832692) (lf 119311441748119) (lf 119311441748119)) (node (lf 134156258083004) (lf 129753378816036) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 7158066364012550996100) (lf 3408183) (lf 6789149506826970382372) (lf 7158066364012550996100)) (node (lf 29140078338053) (lf 105558753935395) (lf 29140078338053) (lf 29140078338053)) (node (lf 21475369016) (lf 86867056361502) (lf 21475369016) (lf 21475369016)) (node (lf 1153045214564942040) (lf 6789140484234552836104) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 92919001391241) (lf 3514795) (lf 140750643134532) (lf 92919001391241)) (node (lf 8560118009301034123428) (lf 7084261372214724771856) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 44535120437257) (lf 900815588086579246) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781959) (lf 129751768203276) (lf 16577781959) (lf 16577781959))) (node (node (lf 44531361898509) (lf 734173610880778264) (lf 44531361898509) (lf 44531361898509)) (node (lf 8781505959783715651750) (lf 6420223625954293252120) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040648847) (lf 1071941932861472780) (lf 16040648847) (lf 16040648847)) (node (lf 1675403389523623988) (lf 140749300727828) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 963853893275631750) (lf 878307491057238046) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1396146674166186006) (lf 810743600907714606) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 48934106603545) (lf 1044926383417786406) (lf 48934106603545) (lf 48934106603545)) (node (lf 3285391) (lf 17181229094) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000375941) (lf 3522881) (lf 7969876235535350530084) (lf 10000375941)) (node (lf 6641602578041397330052) (lf 963880277192015939) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1663171) (lf 7379508369780556333096) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 1153012773199069192) (lf 1892547) (lf 1892547))) (node (node (lf 13624254603) (lf 3482023) (lf 8560172056890246201400) (lf 13624254603)) (node (lf 1417261) (lf 774698305845559312) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 7896107282434980642868) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726091) (lf 8707836057283482812428) (lf 15906726091) (lf 15906726091))) (node (node (lf 936828446616682632) (lf 83568521404440) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 864788446912544936) (lf 783709903146827800) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 5436416017) (lf 747682760227078164) (lf 5436416017) (lf 5436416017)) (node (lf 16577896681) (lf 127553416003606) (lf 16577896681) (lf 16577896681))) (node (node (lf 10330573028832560988168) (lf 783718705078321192) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115288703129) (lf 963875883843240000) (lf 106115288703129) (lf 106115288703129)) (node (lf 123709622395033) (lf 972886381565771846) (lf 123709622395033) (lf 123709622395033)) (node (lf 3211535) (lf 127555697705016) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4765048839) (lf 3457353) (lf 1107982276497424422) (lf 4765048839)) (node (lf 1384489) (lf 117660831105108) (lf 1384489) (lf 1384489)) (node (lf 1026930679425286276) (lf 783720898799976492) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852564549) (lf 7305793433487435923464) (lf 7852564549) (lf 7852564549))) (node (node (lf 95118293082253) (lf 3473791) (lf 1153030369411907652) (lf 95118293082253)) (node (lf 97318390243469) (lf 864770298393133072) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560226109437932765320) (lf 8265105220901695832128) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 909415) (lf 135249460641806) (lf 909415) (lf 909415))) (node (node (lf 99516071190675) (lf 95668451639342) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325255864357) (lf 7896107267041817853976) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632900) (lf 1107970730551590934) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17248755897) (lf 1153029266813255702) (lf 17248755897) (lf 17248755897))) (node (node (lf 972878684850651272) (lf 900814488306475052) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1548467) (lf 756691603917439006) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 792711608869699592) (lf 1728715) (lf 1728715)) (node (lf 3473695) (lf 127556637229126) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204357) (lf 3457325) (lf 135255500439656) (lf 1204357)) (node (lf 999903581552459918) (lf 98961147322420) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12684992669) (lf 810734799982854174) (lf 12684992669) (lf 12684992669)) (node (lf 193520556802136) (lf 107761266884616) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 79791760533807327459983364) (lf 3359067) (lf 882806693846089784) (lf 79791760533807327459983364)) (node (lf 128105521160359) (lf 783712106733486096) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535120453701) (lf 1008900880974118956) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986864231) (lf 1153049057083326472) (lf 7986864231) (lf 7986864231))) (node (node (lf 10671497359) (lf 107212048007184) (lf 8707836094666878156880) (lf 10671497359)) (node (lf 97318524510375) (lf 85772108202008) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939107644646129676) (lf 1044920334828765192) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577880275) (lf 129752305074196) (lf 16577880275) (lf 16577880275))) (node (node (lf 47830836371463) (lf 117658213859395) (lf 47830836371463) (lf 47830836371463)) (node (lf 9002857885867424759972) (lf 810740302372831272) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211661586583) (lf 2097307) (lf 118211661586583) (lf 118211661586583)) (node (lf 3129454) (lf 17181212708) (lf 3129454) (lf 3129454)))) (node (node (node (lf 2483101701) (lf 3359035) (lf 9002758795676143108132) (lf 2483101701)) (node (lf 88255274414894044227608610) (lf 963875879145439267) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 869299194305118384) (lf 1008893184392724510) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 843877) (lf 8560027915313891016712) (lf 843877) (lf 843877))) (node (node (lf 6198790635083801870468) (lf 3260771) (lf 1062963873080770640) (lf 6198790635083801870468)) (node (lf 8560118009301034107016) (lf 7895918111459421437968) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57730333810761) (lf 963865983540887598) (lf 57730333810761) (lf 57730333810761)) (node (lf 1908841) (lf 17181016076) (lf 1908841) (lf 1908841))) (node (node (lf 1225023080250851336) (lf 783715955561054232) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 8781505959233624260750) (lf 756688305919426584) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978771065159822) (lf 10403037198) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2007221) (lf 8560226080294565445652) (lf 2007221) (lf 2007221))) (node (node (lf 13745439023113) (lf 86866519416862) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515577) (lf 95667981287470) (lf 1515577) (lf 1515577)) (node (lf 53332287332425) (lf 972878684984377400) (lf 53332287332425) (lf 53332287332425)) (node (lf 3350935) (lf 13960085584) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3227973) (lf 8560262117887677497380) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 10939433036) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042086981) (lf 864783492532666408) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925283) (lf 936845488643768328) (lf 1925283) (lf 1925283))) (node (node (lf 1155085) (lf 3277173) (lf 7969930289725995352120) (lf 1155085)) (node (lf 59927477723173) (lf 7084333429808762830864) (lf 59927477723173) (lf 59927477723173)) (node (lf 119311039013061) (lf 1008905279020564532) (lf 119311039013061) (lf 119311039013061)) (node (lf 1941613) (lf 792716007318929422) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 1008889885857439768) (lf 10134659219) (lf 10134659219)) (node (lf 864788446778294416) (lf 7084360455804573614104) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 15101206673) (lf 972862741596012564) (lf 15101206673) (lf 15101206673)) (node (lf 17249001657) (lf 17181098006) (lf 17249001657) (lf 17249001657))) (node (node (lf 119307280507029) (lf 864783491928686632) (lf 119307280507029) (lf 119307280507029)) (node (lf 12416622745) (lf 963880281889751112) (lf 12416622745) (lf 12416622745)) (node (lf 761939) (lf 140751448268880) (lf 761939) (lf 761939)) (node (lf 3375377) (lf 17181376568) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355786375) (lf 3375437) (lf 7969822193439333613606) (lf 13355786375)) (node (lf 31338833174537) (lf 1008923975214694486) (lf 31338833174537) (lf 31338833174537)) (node (lf 12027736550504451858498) (lf 7379508371979579588652) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906709733) (lf 8707745983091911983112) (lf 15906709733) (lf 15906709733))) (node (node (lf 774698310208405636) (lf 684626312694005776) (lf 1153035866970128452) (lf 774698310208405636)) (node (lf 130304007577741) (lf 900799095412162576) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663051) (lf 8265105225299742343240) (lf 1663051) (lf 1663051)) (node (lf 131407344877742) (lf 936845489046421518) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 99516071190661) (lf 98966516031540) (lf 99516071190661) (lf 99516071190661)) (node (lf 93089501971846011145191444) (lf 1008889885857775640) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974726248130400518164) (lf 1441947) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1153056760913395896) (lf 8707836062781040951318) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 1269907) (lf 1008900885470511148) (lf 1269907) (lf 1269907)) (node (lf 1564843) (lf 6641602572536254922782) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 7231790284410349322248) (lf 1810525) (lf 1810525)) (node (lf 3195173) (lf 135253218738246) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204359) (lf 3457327) (lf 17181802604) (lf 1204359)) (node (lf 352291) (lf 963877534721294388) (lf 352291) (lf 352291)) (node (lf 12953575583) (lf 864777994974527518) (lf 12953575583) (lf 12953575583)) (node (lf 141302345490649) (lf 127552476479496) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 79791760605869320014209028) (lf 3490139) (lf 1044936280431722552) (lf 79791760605869320014209028)) (node (lf 128104984289445) (lf 85771571265552) (lf 128104984289445) (lf 128104984289445)) (node (lf 48933703852103) (lf 810743595539005486) (lf 48933703852103) (lf 48933703852103)) (node (lf 6912794663) (lf 792711609138135052) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745222795) (lf 963859940119330832) (lf 1153055658985029712) (lf 11745222795)) (node (lf 97318524477583) (lf 6420178589958019465240) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027415695) (lf 10403020812) (lf 14027415695) (lf 14027415695)) (node (lf 2007157) (lf 17181081620) (lf 2007157) (lf 2007157))) (node (node (lf 87421443301511) (lf 123158389817440) (lf 87421443301511) (lf 87421443301511)) (node (lf 9002857885867424645268) (lf 783720903631814700) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8191327264458147414166) (lf 891802896575283236) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17248821441) (lf 108862791794726) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630618117) (lf 3506491) (lf 1044931881579905060) (lf 4630618117)) (node (lf 99517413531813) (lf 1008911880586788928) (lf 99517413531813) (lf 99517413531813)) (node (lf 1153027620096901296) (lf 774711499985092648) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 106994141370981130044981282) (lf 792724803009429512) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379454317793767399558) (lf 3178857) (lf 1098997068146311256) (lf 7379454317793767399558)) (node (lf 7181017131) (lf 7379454313390888255504) (lf 7181017131) (lf 7181017131)) (node (lf 99135754527527676485877828) (lf 8265105211006091182126) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257833) (lf 828759097855115276) (lf 15638257833) (lf 15638257833))) (node (node (lf 97316511015049) (lf 864780748853870616) (lf 97316511015049) (lf 97316511015049)) (node (lf 106114751783081) (lf 6641602569237720039448) (lf 106114751783081) (lf 106114751783081)) (node (lf 53331750395977) (lf 882790748645785614) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986896983) (lf 1153055654958497812) (lf 7986896983) (lf 7986896983))) (node (node (lf 48929945346057) (lf 107212987596830) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362543145) (lf 900818891990171700) (lf 4362543145) (lf 4362543145)) (node (lf 12691792317210438565960) (lf 936856480001851419) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3178761) (lf 15973351534) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1006706695) (lf 3162439) (lf 1153049058962374692) (lf 1006706695)) (node (lf 96218610196615) (lf 117653516156995) (lf 96218610196615) (lf 96218610196615)) (node (lf 97926090784102505085681668) (lf 7896107275837910876200) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 7231952413996934955016) (lf 1876069) (lf 1876069))) (node (node (lf 42334217674757) (lf 3449251) (lf 1153040264211398712) (lf 42334217674757)) (node (lf 11068532857727317475340) (lf 7895990169053459496976) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119310502109321) (lf 900825484228100160) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315693613) (lf 101164599672846) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161207443) (lf 89620802142238) (lf 14161207443) (lf 14161207443)) (node (lf 16308936883) (lf 8264952076524132401176) (lf 16308936883) (lf 16308936883)) (node (lf 14430134419) (lf 10066550806) (lf 14430134419) (lf 14430134419)) (node (lf 17248985321) (lf 972874286602321942) (lf 17248985321) (lf 17248985321))) (node (node (lf 101715094446217) (lf 92369916100648) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416524441) (lf 123155772080204) (lf 12416524441) (lf 12416524441)) (node (lf 1558296054108602394) (lf 140751984590875) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3178773) (lf 127556503011396) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208417415) (lf 3490125) (lf 9002839861568947552294) (lf 11208417415)) (node (lf 57728185999397) (lf 5829855753602429288464) (lf 57728185999397) (lf 57728185999397)) (node (lf 12027736550504384708614) (lf 8264952087519248678956) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443613413) (lf 8560181037701221892104) (lf 16443613413) (lf 16443613413))) (node (node (lf 1171471) (lf 734173610343907344) (lf 1153040265016705092) (lf 1171471)) (node (lf 8707655931444491223180) (lf 963849490866470928) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1925323) (lf 698134917183275016) (lf 1925323) (lf 1925323)) (node (lf 7315726417) (lf 8707908115977032499214) (lf 7315726417) (lf 7315726417))) (node (node (lf 810733705035423890) (lf 105563585798208) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 101716973740181) (lf 756691609286148126) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426915254295) (lf 13154607172) (lf 65426915254295) (lf 65426915254295)) (node (lf 17248985325) (lf 91270471270436) (lf 17248985325) (lf 17248985325))) (node (node (lf 990878240020267148) (lf 810743601377476654) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 855787295240175770) (lf 774706002963824670) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1843421) (lf 8707529810309797806088) (lf 1843421) (lf 1843421)) (node (lf 3326245) (lf 129756331606096) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335435) (lf 3424565) (lf 135256305746036) (lf 1335435)) (node (lf 1400995) (lf 900825489529700416) (lf 1400995) (lf 1400995)) (node (lf 175926223011896) (lf 900806791993557022) (lf 175926223011896) (lf 175926223011896)) (node (lf 141302345474257) (lf 135249057988616) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 110511187370119) (lf 3408225) (lf 1107986675215024184) (lf 110511187370119)) (node (lf 101716705222793) (lf 6198817656675055681552) (lf 101716705222793) (lf 101716705222793)) (node (lf 48933166964745) (lf 864786791067549742) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257831) (lf 108861046964236) (lf 15638257831) (lf 15638257831))) (node (node (lf 11745353871) (lf 1008913528579162128) (lf 9003074085033454960744) (lf 11745353871)) (node (lf 131403519221903) (lf 711652309108768792) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040845521) (lf 882790748511567884) (lf 16040845521) (lf 16040845521)) (node (lf 1675403390463279156) (lf 7969741118750436147220) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 118208171532423) (lf 878297595452440606) (lf 118208171532423) (lf 118208171532423)) (node (lf 3422871575) (lf 94568469594156) (lf 3422871575) (lf 3422871575)) (node (lf 9076798001593970114710) (lf 828753601303609382) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195139) (lf 129753513033766) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9463472261) (lf 3408193) (lf 8560118002699601379364) (lf 9463472261)) (node (lf 125905424130181) (lf 109964249628744) (lf 125905424130181) (lf 125905424130181)) (node (lf 614467) (lf 7379481348182792060968) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 7674593206973476683784) (lf 1876163) (lf 1876163))) (node (node (lf 2885787659) (lf 3244397) (lf 140753864360052) (lf 2885787659)) (node (lf 15772000427) (lf 8264898028930557345808) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147973) (lf 7896071253637961613364) (lf 128106595147973) (lf 128106595147973)) (node (lf 1049465172316979368) (lf 7674674273965792755724) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 114908697043081) (lf 900827138058944536) (lf 114908697043081) (lf 114908697043081)) (node (lf 97318390276241) (lf 8264916047727113371672) (lf 97318390276241) (lf 97318390276241)) (node (lf 53331750395921) (lf 1098963530759962638) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880279) (lf 107762206408726) (lf 16577880279) (lf 16577880279))) (node (node (lf 48932092846101) (lf 1008895937332641822) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953542169) (lf 1008905283047260212) (lf 35737953542169) (lf 35737953542169)) (node (lf 14564384969) (lf 1044942876092203076) (lf 14564384969) (lf 14564384969)) (node (lf 3326217) (lf 107764488110136) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543626759) (lf 3293511) (lf 972874287676063782) (lf 1543626759)) (node (lf 1035923583082487970) (lf 123158389325900) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 125907571875973) (lf 963862685006069800) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047258149) (lf 8560117987306438590472) (lf 7047258149) (lf 7047258149))) (node (node (lf 95117487743115) (lf 3359103) (lf 1153055657374416952) (lf 95117487743115)) (node (lf 97318390292621) (lf 810727102864588816) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107132035209) (lf 963875879145537600) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676909) (lf 118756785979406) (lf 15906676909) (lf 15906676909))) (node (node (lf 46732801155093) (lf 94568940011564) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987412517) (lf 7896071238244798824472) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327403610181) (lf 972862741730230294) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443580601) (lf 7674674279463350894614) (lf 16443580601) (lf 16443580601))) (node (node (lf 972861642219094152) (lf 783720904101576748) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 499739) (lf 6346436652957855711262) (lf 499739) (lf 499739)) (node (lf 1810587) (lf 76974940848136) (lf 1810587) (lf 1810587)) (node (lf 3490073) (lf 135253084520516) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1122313) (lf 3473749) (lf 7969930279830390702118) (lf 1122313)) (node (lf 97318121824421) (lf 7084234350616960499728) (lf 97318121824421) (lf 97318121824421)) (node (lf 127008023060679) (lf 7896071249239915102252) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547813) (lf 8560226073697495678984) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961448974183116652550) (lf 810737552788455440) (lf 7969930297422576746566) (lf 9961448974183116652550)) (node (lf 1433647) (lf 711654513232298008) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 10402988040) (lf 59928820162629) (lf 59928820162629)) (node (lf 202317522337872) (lf 91269397528596) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 1237015) (lf 109964250284104) (lf 1237015) (lf 1237015)) (node (lf 103916265447589) (lf 864778000343236638) (lf 103916265447589) (lf 103916265447589)) (node (lf 12617969311018801217558) (lf 15570526312) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 140753864851676) (lf 108862657576996) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 1302559) (lf 107214061273134) (lf 1302559) (lf 1302559)) (node (lf 4094074925) (lf 7084333437505344225310) (lf 4094074925) (lf 4094074925)) (node (lf 1843423) (lf 7305586267904576503816) (lf 1843423) (lf 1843423)) (node (lf 3326247) (lf 17181573200) (lf 3326247) (lf 3326247)))))))
set_option maxRecDepth 524288 in
private def p34213 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13048ef459b8b3617842ce52538ac2116a928c67d23c1452e221914aa49f1a542bd8474a49b48ac02e924b9176492604987bd91361ef28e2c1d300d602d246ac21323891fee3fd87c991aa1f22923c6510c8a49162c5848aa487003c00581a0a483002c0d1523f842a09bc12a91e901250e5e2a791c687270e5c1f38392a47b180c23c8594a2f301ec8bc523b833218142cc52398bfe18a291bc03f015e0054077523583523c0c0de8fc4835306ec0e08f0a834b06a400b81a4a46748cc91a8f8504ea3f1a91ac27904f63dea919ce171c1a09dc70352319bd238741b68e06a45f086c0248246a45b053c0b9480f918e203a065c5310a52032c090522b8d161aca914c681049d489e36286ee841f0fac1f28601041d489608a8026a4471b8c294426588320992910c6390c761bba90fc3b116c1450e8a1830aa43b03545eb5215907622f2405d21510151e763ce88b68463084c01a82d10461486e0a78178a433030c0905217818603ba90ac8dd11c545760f6915d0bd9484e10e86a904c9144620a8510a42317642ee85288c5b0cf41e980b8841b181c106462b8c5a1764315520f91d620e61f18849107148362ab86050b29482e1d5920991ca20a646b8828a40f0bd417e82bd01d9461e20c9186a40b019c2b9843d0d121acc45b88d910ae11da0fdc1eb03f5480e1e9842ea403180431251ff818603b2466c8db119947f610f82bd004d479602e91e4a3f7105421751f98f6e1e763ce885708e547de00c8654a3eb1a5c239c43d08e547ce18e86eea3e310f403384748e4b1c94467c7f31183230446751ef83a646d28f6c04f02e947ae10e86a50ca947a63fc87b68b0f055c2c385588fdf1fbc8f3c8db0f71479621e84730122478e42b88d90f6d21f646b887ca3c3110c26b91df808a119a8eec0090fda23643cd51db842645cc11a4459887611628ecc43d08dd475e46c8856a3ab3de47d9826d1f21474e1098230a3a301ac05851cf80f614aa8e6c43b0cba129422c51cb8f861fc28e4c2e107ed471e2ff86248e171c2c2f651c586ca197c01c8232a387197425486b2a3830aec0648120a37f053c0ba40f58332181410840f181e2003407a51bba376183a100c1e9030608028dec611237710948dcc8a5114e21122e8c1ed0419144615d83330655142e28585d10a2146de2f885af0c1510de2c084358f621f920bec7830f0a1c2433b865482ef05dc007817c8533086c021867f070a0a6412640b9886e0f9421a40b78172002c05b51b580d602da8d9c04f08c51e863dc879f80121e843cf51b18c2246be3c78f97a266227279cc8a10fbb235c3ee4ee18ce6118276cc675050a1afa147c21d051e098a769d18f0f753b4632f82309d9b087434f828b04c1222e22284c50d3a122a416c04f02f11e9e46c88b6810b1e9c44585b88107053c0d34007918220b2002c05900b6015c02a8005000e3b3479c8f3b062e4612002c083010a016c02e805700aa00140008edb1f5a3e5c18b821d04ca097431c86430d0a1a7c13f8fe71efe197c35988b90f421fbc11882c705a21b847f440078256016c02b80071f32147476940078256015c02a9185000e3ebc18b8edc800f01548c286ab088a048c02d8057000e3b6425d848b0c06163c289851d1a5e17b42fb8550800f015410e86ab04c64614041808500ae46bc18c8317051609fc7728ee1000e3b428d7c12b00ba015c8c451ad8886086c0288026a35719e423051a7a34e1aca3d5c7ab11a146a628985190b1e17b269ecd3d0bd9469e8d088b8a34b1a040288464a347226c42951a191b61fba8cfc5710b712d962b08b64a33b05441fb47f7809a0e2c0bc40078d0e19740028001000e1acc06a88bd04621ebe3d787f6819b07c4066430f862a0c3c1fb518f9182222a3dac7eb0c221ed445447e1a31e1f828cdc6e306553b6676c8fab062e3e528ccc6a904c5465e10e8264a32b05540d05193829e0682895c5f92255464615d83310655463e470889ca31b08e4179518b8a42149c7f151899f5e3b5428e8faca30f181c0f6811f041d461610e86ab04c9460e20284328f8723543e140078d0e001a8c0c65d0cc61c028bac1eb22e945fe0b1917d90a21f6646087d8917f235445f48238f6a208a8bdc8db109945e6355826291072384441516d91ba202a443c8a7110d22160f6916c8f631ec4442517783d645b28bac40503f545ce429889b0fe922262dc884d11b622228b6c5fb22d945c61e986bd0ee5001e00380010cba1164359916f909a236c45c516d882607ea8b5c33722d1237e37e88df11c2230a462c6fd0f671ecc462516987a210ba898c3c72261459e1f9832ea2cb087c11083f6a2c70aec17c51618f661f4c096515f846e1024179515d82ae08328adc83f103b237440e5159888e11242f651578aa616028aac2bb08120fda8a9c40b02da07e28a8c40905f60be411b834ca29f07ec0fb840b02f14536150834ca29719f423347f991b21fe28a4d12d084d451e47591458842211e3da884691571e744558636a2871e3c8a0c8e7102f231c40b481391c2204a89fc14f004d44f60f6820ea27707a42128203227320f489bc8e10fc144d647487e9914e1fa2899c8e111bd44c6200842ea25f102417a512d91be238441e512b881e07ea0fcc1eb03f144a60f48200a24f02b40f351258772109a891c4f70a51) (ReplayFast.packedGroup 6 0x10ec0a6800925254c663d6886108ed4c5e0368289015d4c563018594a6274684119531180de1334059530f8c0e1742986c7d90fe54c2e02284d901654c2632f86b2a60f217c45d93058d1a4ba2963c03d258e08ca981c68d04e60952980c05b04e64a9222bc03b08ad4a7632e929d247d4a862ec85288d93019495042c58d920b1297fc60f106a227a97ec2c30ca94bee2f085e70a5d4be62f285eb0a554bde92f8310a5eb172c05742c5818a0b12979c4170865473627f91cc88af158422b523785de48da978c42d06994bbe216834ea5db17dc3bf52eba3ae47d292bc68b08e6197492b52e98cba1aca365c5ed0d961bba973c65b0d6548fe01b923ea5cb199c22d48bd830e060c61147cd8f9a22f23d1c7a301fd4b8e20281f8a5c3105c10448db86aa05623e4c8db20651e8e3e487a2a5bf0a2403688d6a5bb180410552db80de231a96cc6990a594b5e44c852ca5a3181c10552cd8a021162956c66f0d7d493e03581a6a49b1a8c245523f8a024732384c7750e121dca8a7c5e10bce14aa768c0dd004d2386300913c91bb03fc3fd825491b740dc138902491b3471c2ff92d291af0c64352826080131f6400448c98d56122a463c69d09151df633b877c916b456495648b3850e098a458c05b247d22be250924c914f07ac8a748a580d24b4244dc49d253d226634c8530912f10f4927489584263b42101c1e9040508be109822e846b084c11a422d842608b2119c2130465115e21d845688bb10ec22e420583d2081223ac43d08e9095610a825488ef10f423b484989524b323f5c8490fd51f5642487d4906f229c41b4881914e229243bc8a7110120ee45388768fbf229c3ef47a590761e923d6c83b0f591f3641d87cc8f7f20ec3df4833913620ca3d4c89b0f51223644d888c90bf226c42f47cb91361f2a43ac8c710e9219e46388669007231c40147d3918e1f4a432c8d710c9207e46b881e906b237441a480591ba2012438c8dd10e121ae470886a904b238441244f591b613d23e0c8db0f811e6e46c879a8e0f2324383466d916a19b231bc8b30c6d224e4588636912322bc31b45d79132175a447c8930bad21b644a85d690d7223c2eb4837912e175a41ac8910bad13d643584f4906721b427a43e3906e0f8a418c83307c5201e41a83e2900b20c41f142b9900a0ae23d2c807057100263d280088f471e8c004479b8f3600223d4c7a900111eb63d680088623018c188524780f2491a8e4c49f2391099610e8264a453086c91442318cca08c22c3c4490b0d47d603391f481eb07b407a48d584ee23528d9c443236546ae22191aa9dc3110c7704ed98d3e3b62895c1eb225505660f78158858b087c1624261843a098212fc21d04bd07d60f581f483ef07ac0fb41fd83d607f2127c21b049d093610d824c8493086c124424b8436092a12ec21d04b9118e221846288d3110c234448b888a122a1acc22106b115662248558848f086c123420b83da082a108c1ed042108260f6820888c3110c23052d580ee46622c9c6a70b250a3e03b828e8193087c0644ecd80e63b328c2c07b2309469622191a488df1a2c21e925708dd46d6144813723694afe0c9802685fb12a495f42f785ee0fa417e52d38bba14ba968c29f026e02ba929c4a924a54b3e09b9262a59b00ec92948578bb2177429547a78d16215c3d3922aa59719e41c052c982aa069a963c35b02f14b1644f860c8fff20ec3ff4857887a215c23a8571034d4b0e02284d723894b063629122878b10741e2479d8d161e7295fc03b238645bc92952bd8f3e216295dc5e70b3d4ae617f80fea56f0874354825ea33308748cc52b58ace4ace44f887b91ba21ea929c43b0cba494a958c28722f14abe02d86b3242a4a92950c43d25414ab638585ed02ae156222dc43b08b5032636480c8a3f31a2c8fc52ab824a0242954c07724254a9e3458472a54b00b40de8092a547045c01352a18aea11d294fc65b24554a768b7922aa42b48543df529ba3ce024a94bc1d7252d491603c92448a4b14942f64593888a01e42c9848a8a630a8c35f452d8a5a178c29852998cce159439147c591b21f120ecc1d9252f010405a526b8ce649aa94ac0bb01fd20be470882f07c54a4e0a681b30ac200ec0b15291837a158c2dc485b90b60c42947d28b011d4a363378094a5171efc41d886108e310f42385289881a0e32943c1d9250b01040585179843a45e2941c1cb01694a063d58722a4ff1d2c05c44678886119a93ec47310b703fc3e4885aa4d3179c2f18594909b213446d806724d111962f385948703110c025846486ef0e041bb83f6841b083490c52458d3a111426492449d9b0c5c766527b8aae166293cc6470c92009a188c69108e5032618882e101920b128e4c05d24cd22b625f86be90a7236c45686368efb1b843be91c884c7087413147ab8f56214a93bd26f0ca949d68f3808ea4d321648fa4097a4d2023a04ac6c50dc1000604a8001012d49ce21d803108b549c60e68082a4d7110c935526f89ee1b328f3d1e7109949b601891dea4d7013c935428f8d3e0a3a935c4d508cd49a63df883b10c247d2933c43d0d2a15cc23a526586323b32931c1db053e02da930c8bb0d650b7e17582df07ed497e8bd8858a4bb192c377525b85de03ba92cc6590d65495e3599255a3ae22da8efc43b0cce157c22d459d888a)) (q (ReplayFast.packedGroup 6 0x140c27f8d1e9a4334842828db8a9771a2c8f254b985660b649c788092266204c3c883a1061102162b9808524cd52de03d8262a96b0e1412454b3874e108c4148840a96345dc0239482a95f06740cf802687170e2ca4954ad85820caaa55c087026152a630281990415529e30281990ba152963ea88a8a947179c2f18598a943080c16dc7e10c1d0b5e16d83dd05ad440689991370f1e080c37180f70a6543ae30192bb0a6539fe8758e7f092a4402a4fc10b090a14b2a4ec4130f0518962fe85bb0c49526e2a985a70ad5526636794418bf65102a41c5fb2905525e1eb8339291d52560b68392a87b0ff4a2148778be621dca1e54938cfe093aa48c5fb22a5523e12b82a4865b1c5c2b54329865a0fbc194548d8c0606542e18598a8bb102ca2e420582fe03dc102548b8f261e12a44c19b03c9521e42385d6a90b23943c65483882607e2a40c0cf101951fe367946aa8fb155c0ac547b882a0d22a3cc3d528ef1e54218516b882a45aaa3ac041016551ce2e48626a8e3204c404546f8f324f12a36c3d5289951ae2038784a7a717dc20393d2a8d31e5c2fb8626a8cf01cc12e54658566094c1845463a2f214b284cd0990eee4272a30c4f9019910be20a833b085d517e06782d2a8bb05b40fa545b8cf6092a898c415226151662c28532a4bb191492e43978bf20e5a387c70f0ab1515e03b9192a33703dc8cd54558e5e0e3a40cc8190615514e2fc93f4a8a301dc12e480d87fe20329dbc3d3276d20361a983b3044a0dbc40682daa17740e485d944f8cf6092240cc7e9103151362028430a89719fc33d8786a8930cdc21954478ec24f7aa22c4070f2a4f0a898c33b2261510e15982d8a883104c3c2543f8f26189a406c81f101950f6440856f09fe182aa1dc0cf22ed50e62e48396a86f1e4ca1ac72f0f0550ce33b8094a83713e4a0d54318bea1bf4286850b0dca1b9c2798451089e50be3d48892a85b17e42e4879327bd50ae1a0888787aa50022c0c8870b0150a63ca94278806500c9fb542588061e54a01542380f20792a0ec0e5283950861de8420a83f1ba43c7541d81be009aa0dc1050199506619f82370549505e33c8466a82b10443c985f70f05504e2e494118f264fc2a07c5f927bd5036352825ea813103ca04540b84d64182a04c5f92761501e33d824ca80b17e49f05403a2ee17ec1778784a8031e5405c53ff846e0e3a9e0c40306664f029fec0e722ed4fee24186548753094c1d453f981ce07d29fbc3d501714fd62a79238a7e71e642e493f18bee4f7a9f7c5f727894fb62fe85bd0c4d4fae2d08396a7d316f48e353e780e6009a9f2c6e911bd4f8e2fc879927c317249efc5ff0c4d4f763cc93db8bfe153c2fb8628a7b3205c41553d7879202e29eac1110a214f4e3cc878491bf237c3c753d18f3210ca403c35304a6201c40b8308a65b1cf41a9932ca79f101c9e153b988324ee29e6c78d226a080a9e5c39507e60bd29e4c8870f214f1e41b88e8a78b17f42dd8626a7870cec9e0c41508654efe2fc92e2a77b1cf43c653bb86a620ba9b7d36f0a0d4ee608688e087a30f449dbc34301714ed6086832a910f221c47453b38cfe09229d8c0e703f54ebe0268246a75b19d412453ab8bf245d29d4c5f903f54e9e02d849f0d2e024c8f18474911306fc2b0803b1112116a9d2c6750086092a96dc4cd25b522b633988ac800306ec9a387ef00014e8e0a781cf008e05e28b9c03d26d245cc8ef53a1808e05ec0f581f30bd944fe038913ea73f1a5c12a539d82a20d629cdc65f005e1ee43db91a10ff22254119930307fe0acc9cd400581260014000539b80b64c0c1a9830b102e201a9ccc6750d7d494e01692a523ce494a972c56525c94e5e09191e4a72b1ef445d93938d1a1aca9c8c68d23854e3e417880905b14e3601684ab26694e2e1b2822ca7131fbc119429b809a0a6a963c66b258d4e1e302913ca45b475c238470d8e1a0d621c4c04d0712091c207922ca70b013433f838b04994e0e0258462a70300b40dd88aea6ff1a040288468a6fb00c4049537b8bda054c2ac5363862e4d8a955c02b00ae4aaa9bcc58b097a23229bbc293070a09322c2c5890b0a17b2986d30d046549863de9260a6eb19cc2688380a6e7013c8a553718a1a4dbe43a886c8a4b0a1499845238a46149214dc29b0cea4db61c1824ca6d30d9c9b4536b8cd611629b4c66904654b3633592cca6cf134435f53658d3a1afa9b1c13b06914c369868162a6c3053c2e8535f8d2609529aed2eb0f6d47a6349805b02520c1404891e904a94d6e0a0834ea6b302f418280fea6af0b944598639049a4d561ba830f04b90b96172837f048d4d4e3558260a6a30b741fb514d863610a48a6534f805604949a6c05706224d2e8f1808ea69301b405a51d183a647429a3c03b06ca08ca8e2c4e100860a748e2488f90fa223a9a2c67f04994ce601e8493267208ca989d31311714bd697a80b2a68717642cc5341832a056299fc06b03a202d299ec06d26614cee33a824aa673468445c922aa66f00f4335933506ca21543d78232a66b158422d5333a5d61fb2998c69f04c54cbe340824ca65b483c3c5532ba5be14b2994c2e704954c9e0d993258d9215d4042c08510b94af60a680bd00664af2991c06b03a202ba95ec43d257a1b22990c043048d4c7e346931d91aa197c8d3531b8076) (ReplayFast.packedGroup 6 0x46646ed85991b2e367c3db808f091a127c4648dc89b3f099c8eb91c922f237226cbc0851b2634d40f581231b4a34c40928d251b230bbc0784d8783de17942f481ed00ee4b548bc85950355352e09d8da49a6b09e46b44d1d810a347469a8dab274d34d66828db51a1d34760428dd90c76099c6d082e9009a0124005802900a2235c6c3936319fe02146ec82671a6a367c02b8d1d1ba236c46928dbf0956070405e8125011e4d343db8dc90f8a4ae49a94d1d80ae53dc13d8d4b1a3a36b46d781bd1092049493a4d879bb2099c00588d71b2d18ee042826707d60fd46c3863b1b2219ec6d082e9009a09241c8875d1bb253fc6d34dd9a4f2343c68182711a09369e2f58d871b22099c6d0800b0bca54126cfcdb304f6376269acd3b04f634d26c8c63b1b0e021413385eb0bca3404a7f8d9f1a0a36d46c88d0e9b3f361c13380850c763404a7f85eb0bca367c6c893a69b3f361c13380850c763404a7f85eb0bca36ac6c8cda9099214aa680cd911a02340c1348d048c77361c042863b1b4e1da46cf4da784ce0fac2ef867b05d252d497787829b3f099c2f585e51b2653fca8285e50bd6473c6c94d3383d607c4699463b8ed2369c17782670c76002c6d08d87010a367c6c94da784ce18ec0058da11b0e02140f581f101e6367c3b48d929b3f01cc0a3463b9b0e021413383eb0bbe18ec6cf8da105d20124a5a8783085a0d1c08881469b3f1da413380851b26235c6c38d978bca17aca7f852e8c77021413386390c7619bc33d8d9304c21d9c19a8d969b27369c9988d0e9b0f4d942a68d9f29a64d940a082671b2619ec6d082e9009a361c3b4875d1b71361e133824906b607c40f791ad29ca35dc6bf8d4304e609ec2568d6b1ae64664a5a8d8b1b0e1c1497287ab8f564a626c9d4d328b6534c1338d929b3f534c133800b1b42367a6c9c7691b2534c669d82791a61356e6b082791ab5534e0428cfea6cb021467f826729a619ec6d082e9009a09241a783c907d60fd41c8875d1ae609ec6bf5279a4f24d92a69c2671b3f516c3b484db1b2736a46c8cd9304ea09bc6c84d939b3e09ac6c9545b9ad209e46bf53a79b6209e46c94dab84f636aa6d3d3a71b4e09ac6cd53a784e609e46c853659b6209cc6cf53319a0609b4680527984f609bc6d34db584ee09ec6804dab9a1e09d46cd4da98d3e4ab26d2c1f103da0c5c0904da3839602ba699c2ef01d5346e33d82f1049502161338d33010a4cf46b54085810a35cc13382691a3535266a4827704e236426a4cd9304da367a699c08504ce35cc6bf82771a3735a46998d6e810b099c2f285e91a3606b40eb81db03a236946a4821d233253b42cc93311b4623246da8d591af235f46a18d771b1601940424da3814649e41314d499b4635226d2c06900da01bc6d28d4984ce35bc6a48d331ad136962f285eb274e14ca6d1c3eb0bbe538a68dcd1b03de07b46ac8d9980d60682699c0431b41346e68d803f1ade0104021804504ce34cc1f583f51a2e35a46bb8d431af614046c78777072a54046c34d33828602dc26e84c71a65365633793649a6717942f4817f0b2e35e46998d7c9a8f1cbc1ca4d1b84ce0fac2ef8d471ade346c0578d951b321b8419a94e304ce49e41308d491ad136660f781f129f5365e1f585df0dc219dc3c14d9583de07c4326864f004d346e0378d6f114a346c97c4d499ad609b46bf4d4784ce36846b74d1b9a36050c6b74d458eca1e0a699cd432a1a35da68dd4f902fe099c2f285e9016e02bc24684dd09be131c02a806900da165ca698d471a8a19ec6d0824b05e2346c6df8d511b9254346e84d1b842a1a346998d1b1b5636a495e8d489a8b17a42f2817f0b2e35146ca8d972a1a36641368dd09b2f37241368d969b2b36541368dbe9a8b35441368d449b430ba4a2d4d478bd217940bf85971b4a368c6d08d472a1b15d42b081b316e14dde8f392a48cff19fc9bb530d8cd20db4986550b8cea0a5c35f4473892a11caa84c13f2a0f00fc059550591ae14baa7fc31700e6235ca7f550384d60242a80c36d0aca332a46ec06f008a53b4260864108cd1a4e182869311b953fe2f585e526a614a2a7ed139084553de25684b51b794d4e03d9352a9cf203c42153a78032006c34c94e6801300240b14dc7836e15d49d34db59b6a53dc24984a91b8d36d66da8dbf093a36f2a7bd4f71b9153ee31f8641004d53e633c804509a6119aa61d4c31aed53de2488dd0a9eb1e5421954f38c7e1b82a78c4450a5153be26686bea9db07bc0f88443008a009aa72c1ef03e234648d694e49ac70a3c6b154eb8e521e0aa74c7290e29539e33783f50bd21b1432a875f0ea61c52a72c02b0062347a042c5610109472e972926d1a9d036e8e580da9b730fac1fa93ad1b7201341c854e38eca53863af8782a9bf537c24f84951b79537e6da84ab1b8d3466017802b1a310e2e026838aa9bb15c4a6b54db8cf20252a6cc4cf08c149f6031927ca9af017423a54d58d8a47aaa69c1ef03d605d2a68c1ef03da162c0d154cf8d121acaa66c24105e5532602e82752991532e13794c98382024a93cc1ef03e249e2a63c3eb0bbe1d743b18782a983530411854c580b206bc04654c39af2124c6bf54c18fea1ef400254bf88b2479c04854bda97a01440228d00a97b341c0218d949b7307bc0f8824b043618fc0134d219a42))) (q (q (ReplayFast.packedGroup 6 0xee459f54038576047c6a0919125aa0cba9f3c355004d4ec6204915522ca0d5c32a53a787ee0ac416c538b8bce14a2193c32727160caa9d2cff51f0209b47cc52fda2ca4bf41fb539f962608045c4539180924cea9c5c07304c54de60fd81f9008e485a9b5ced526cf3144652946726cb094c7c8536386ae0fda9abc0fd04054a7694e8394a6a30fdc8b282bf0ca94d2e22394f0a60310249805347a9fa080299cc40906ea4d4299ac04b08d14cc67058f91265301b412e531b86963ef2981c34f1f794c0617a837507ed4bbe1ba82faa5cb0d347de52cd80924ca2963c19122514ae61e18426a53b0fcc17d529385ee0bec15d834ca523180c297528181aa52aa93cc4790b350a06140935682c700e40b14d2989be34a25b2c4ab16c91a4e0308692a4eb016ca65526d893e532292dc0352981494e254925290b7018c42d52578cd64ce2924c499253948a62499256a3ef19f423051cf8cb6533a691c6691a4511ce02e8472a397155ca4651c9880e51e28cfc02d298946662089402800b00ac002517d84e24e42769c40927fd377625a93009bb700e49c54dd98ce64d9a6eac0352599374e025925a8573085c15c47a5842e1e9227ac43f09e920ce21f88329aab10346aa4d3780de34da6e8c03d26d536a61458da89b97019c9cf4dc980f25342456c69d1159370e255926c9b8300ec9724dbf839a515a6dec40f27610b9614982e49b7301e49bc489780ca225a6cbc41711c135063038d969a7719ec6a0437d86fa34ea6dac67d1a6536ce2fd949c9b630a749d248c980f623226d7c051245136ae89b91331b5536b620b94a69b571e34894873502fe16626d3c5f30a7a18426d2d1a525960bca6cfc1fb296203ba6cec3fd083d366e89b913322520e743c64d978832047c1084d5186aa35426c9c0e728b910de21b91289b2344cc3c74d87876e109a004c0bd006600226b3c1852251359630891b1113a1b8c89b851101ee080a6b1c6071ac3043c89e4d5f8c1e35767cb878c9ab7168c8ab4d558e5e1e026a9c407082e51e21f3c3f307ce08dc17a4d51864e0cac06193e69a9f04b43e791370405353603992129a9701b414480b29a8b010c14a8da09a830124178824e9a7f09942e84d3d805e197c45741638ac60db40b14d3b82a21c3269cc05b260534de26395089a6b46849634d33809e11a2698c6730b3934b601e866b08b534ae25f84669a531a7c14886be9a4f01ac0a781cb034d349668b81251a5d348e1b682329a3f19e4a6c4d1d9aee35f42488d7893ab07bc0f889d513a2009a68dc03d0cd6474a4e4c1ef03e2271c4e480269a330a142f54d15803647da689c4d1282d343e68081bb1a0b49243fa4b65837a2d92000c66b00013406335934699fb2a440af8a7499f71a849134cf78cba11624c6c4bb282d1f5e36286a30ddd17962f28d6e8f3711f427245eb8092346a2f2cd81010a1e6c2f285eb1a021d7c2f285eb010a34043b285df07d61e0a2f5c5e504ce0fac2ef8da1009a17ac6a2898c8bd719bc174872f0491179613385eb0bca34cc6d48d130fae340c67d47d784ce344c67e87d70e6a1d4c3a38cf71b420ba40058db899f733f41338d131b96021431d8da919f6374c2f58d330bbe17942f48d3d091a1f5c6828d191b3a343c13a81b71ac636ca689c69f1a230c6412f4d0f80ae349c6ee81252696499a682c69f1b42002c1314cfd8bca1b8c1338da91a6617ac67e8d03898a14ba67ec2671a6633f267dc1eb03e20bbc67d814109ca012c0794cfd8bd61794371853299f707ac6c84cf79b3a377413a87531b651f5e13387d70d3e34cc2f585e522f2097c18c85328faf021468187d719fa33dc1cc8d0499ef33f46818753074a344a3ebc08504ce1f5c67b8d0119f301346d04cf78c761d4c0e685e50bd207b48c981a500f216523ebc08504ce0fac2ef87d714c2538c6804a6180a236823ebc0851a0e1f5c3af87471a0a340c1cd8d128faf1f5c042863b1a1a33ec2b0803b1a22199c8ef8851118226343a98d130e0a1c724c6c08504ce0fac1fa8d0107220ba49d647d7810a18ec6868267091a12446ca8d088f37360431d808504ce07bc0f68d31044619ec6d082e9009a002c014824906b61e6c3eb94bd1a1e343467d865d09524cd42b088510fb2463c9498cfd034206ac0d6919e8faf35fc1398d6a8f373604698867b04ce0ba4124835b1a3a52d431d8da100a20134014800b0092088c04285e50bd2361c69991990b321e6c53087d71a7634e46968d3f1a6e53dc4c6926c94c335846ae8d411abe359c6b2865d271a158438292808faf015c3eb8dd11b7a348c6a78dd529ee04940d7927523951f5e3eb85771bb6370c6aa865d271a26368be92928faf07ac4c68a611aaa1f5c6954a6180ae07b45308d511aa6353468a94f724da157c21d80bd10aa30b40c487ac94c31f5c6928d291a3e53dc93687050f551f5e0db8057024a02f498d8dbf1b8253dc9488ed3011d1e6e2f285e90b3200a4a5e8d0d19f633dc67e8cf91a2610ec9498561029a02f402f85770fae29843cd4d319a62534a699d4ff00e6352a698c0851b2634d46cb800b00e634c46ad8123024a34cc6924d5b84ce18ec0428d931b0e356c69a8dd11b2e01ec6e48575093e366c01781b700b24a3a6cbc2670c7602146c98d871ab634d46cd802f1ba206dc02c85e50bd2) (ReplayFast.packedGroup 6 0xe142fd948322ee0e1c3c38fb90dbe0b8a1c2d037057653341ad83850dbe1cbc7dc9331172a3ef43a787650ece3eec7d98fb10e0a196c358871f0e7a234444685b6a66310241ad82e326610e1681b82bb26d653341d783850832568ca935037a99a10241ad951f0dbe40dca419177070e0b8c7dc5037a06e3ef2998c4092b1e0bccac68faa85c70b1c17182f12b1e3de47d58669007a08d43f988c10e3e1c9c382855f1f761d547d85037a6024daca8f8bc9299a0ebc3978fb90d9e0d6c3a787650ece109c7dd8fb31f6220f442188410e0a196c89b91330f661f7438f9529206e2344043873d0d62223499885b7074a158c0e15527a6022f22a8fcfb5299a0d6c091872f1aaa3ee43a787650cc23eec7d987050e3e232c8eb86f70de23ebc7db85510a3650342468fad23ea3e429b5c3cf29994d9e8bc8532a6cb3144652936726d64d9407e825d183a502e0cb92d0a06f3114a8f8c5c9c4b389481b940b1ca53896712827304f24092a66d301299a566cacb95252a4e102439795652b4b461cad1c427107a44dc9cf55658bf645dc1778786aa4f566c8c393012b2e5494ab28b61183a549c0c18f3d2b4301ac8ca5525aa4a31441dd8b60ab3f03d45e4559ba99a4c04091834cab3309b47c9556784b60cbaa66c1232ace566cacb94cd26025664ab2cc512aca2d82a66c2bb299a01a40368324ab3b1bb41318324ab37559c1f684192b2e549caccd5251f51549e980812318a22d84a938c1cab2f4c04acac0f529222f221bdc3f306f60bd2ab3d3012ace3ea2ac9cc452a762faaaafd55f1699559eab380f52a49559e6288ca52ace4d92ac8c2f103f9561e12e9058a6030f24ac3438588124c0417a85df070a1e1a712ce2504da38daac7c46926fe012c179558d870a0e0c7dc85651e0154ce20482412a65551620482412a89562e20b8430ab131a94377473388121ccc36f8780ab0f1e54a00840908620fb4204872f1aaa0ba41c7558584a653c2ac1c6e91765340e6818532aa4f021c0c183bb1e7a549c70645e38bc6560607080ccaaff4894968472b8aaa1cfc3958714aa0354043c7557d9f4e0e6c7e748c58d9e2312a66c4091dde5332abdc5c30b3555e62498e72a99b53340575577889a43a2793cf27035e3d6aabac5d100e244f2ab9c40902e203a40fa5571815e3bbc02081f4aadf44cc9de556d9f223b541828fb69ddf00fc0574e97a44a08226f3cde71d2e04ac777556b8bb217742994de19bce37840938e4eaad311e43018528aacf094412f93310d3e09ec7d9552baa56391a9c5c6032715559604383bb1c19558e0068120aac3490c03580aeaabf54ec59240098ac60022aaed3bd03225402aadd55b04ea09bc7bb555b9c1209a47035559aab209c41378e16aab33e7413d8e08aaaf170ca965527881201aca9380aeaaab41e472382752061554e13b8f76aa4f0904a93555184a60eec71c554f82fe170c0f2554d8d7a0aaaaa5c7570555552635e8cdaaa8f022466d5545807e0bcaaa1c7350f2153c607e93570dd253c43f3554180ee235aa9fc071238154f60368262a26b44d4a0f553b8dd24d5c89a878e8fb720943ed55398abe432aa9bc6cf0e01395672a932920d154d62d981c8aa6703a417951578b4e455aa98d2b7281a461412e946700ee43aaa97d14f0b2d54b695b918504ba01dc2cd552b9c6a09b47475529969a2ccc9ab9365277a2c948c2825d16ea067c2cd552780820e32a92c3b9076e2ccaa91c4272a430ee45894d0587e60e5207ad49101e92066374881881eb03d493c81ad06b6109441f884322da21c43e987b317ae2e9436c854101aa1c0409681310a160b5c32f8057005e12b413c8d04a9db07941448f92a95b1cd43c6527987fa2e928f5c3ed06aa0f9e912913c81eb0f3c39794e3081a048c07a82bb24f208dc769833107da0d5c1f382f30dbe1b7407691ff004252b48f58324a4f303d41e78123172a2f5c1db8d870a8220f489b9133277a2f742e194ff17123f0c3c691290aa21cd40bf927881eb0f3c39794e32a4208dc76994ab07da2ecc5eb854101ea454636793e481eb2f5c2a08bb3081a048c3c391510bb2033c8ff80f50f9e04b489e94ec81eb44dc8999357277a2e2407a8bdcaa430f3c091834d172a2ecc1db825320b21ba4a06909aaa3f150437486fcaa3b180c4644d059a0a08caa8dc54119e50b0e161926ea7174e2c2cb55198a82353aa1ed4e72879545e23c84e4aa2b08f41c9551384460e3aa88c06900e2077a0eac1d50ba1543e23c852caa1b45e42cd5509833612042cd5505889a142a6a8c3ed07e63542a80d13522514f9e11093e6a3371e3c8cd8202a9ff06646a054fb857e0fda95fc197257d53de03480b2a9e3205c18654ed971203f45d954e584861cc41c95161a2c21f9a912c11b2449534e412881304a60edca6952a3823a4a8a1d6c1ef06aa4552183c30707c20eb208cc6b90e621dc2089c1190225538e120816f072542068408f6d07324352a6cc2a700da0abaa69c3a907c20c1aa68c24123fd532e90c800b242d1eae38287aa84c301dc13054c982d205c401354c5a272080aa60c6bd267552f62df9278a96b2dd40c88b24a9570fcc1f4838e8227044c013549d82ce009aa46c5d122ba069a38ac3570e291eae3d58dc0a8f30e3c1c8804d0495516e4f789f30ca91f7e3ef8844a8af)) (q (ReplayFast.packedGroup 6 0x577c41880f5177e2ecc5c49357226e20f4afb8bc92bfb0fec21255fb8aa2424aafcc8312bef0cf41e99400abbf577c5d955f187f656a6ad48424abbf57c4aef437186a60ec41b855f582be2f6aaf9c15f1e2d577eaef8bc8abe303d45df95ef87f6549aaf6c21b043a0a9aaefd5df172957ae01f80ecabbf577c4185169882e45a2aefc33d082e100c90154ed830e4fea418cba501ea20c45ca8bbf17920ffcaef8425273f20f489b913317121e34894817f076255749cf83a517ba0f5c2e194ed1f51579689b913304061e3c07b95e4abd303c475755e78a8e336aaf2c6e3065d20c63ca8830abc303c474d48319062101ca248b94abbf461c41842b1904a20bc1d382b104a20c92a24c415289120c641895df17f654ec63555df90622e24ad18bb2ab93304c64e95a385662062418cba501ea2efc41895a2ab8f548c20f55a387fe2ecca938bc89063568c5ca481f903e20c2ad1c3d30f2a5666203958aab2b44e496354578d7a0ab2a1ac3b118254cb6374932ca863094418453fb8e7a482c9de532f8cea09328adc051265d0dc620f915b06e13ae61dd83b316ad3a761d983b719812dce17c82f500924d12390c01f002203b22f5d5991f8d0b8e206943481eb03d48c382e32b2a17ac8bb872102463ae474d834f079a3a74a2b85eb22ee56545e4494f8252382a2f5c7212b2a033caf085fb0e5e10343c386cf05c6048ca589217290605a4ae881a101de031c9fd80bb0bd60f3413380f505fe515c7e58ed71e7a109c02f883d107e210c899916d10e21ecc4a78bfb1856040416b85410f8e34d4285494f80be060c0c4894f12a62dbc5b9878d0a821c14a185457a8ae0ee4ad395c716494fee09195a319c24d942a088df1e86180c37195daa6cb30740c18b608bd7565439082e3024657842fd840d06b61cbc6d987870bd60d3cae48f791f721d943b3874f0cd23ecc7d88fbb0e0a1c7c46588d323ae1ebc9b28e0b005e4feaacac0f528ef1054393c40d079251da390d5df2b2918c639386310e41578e2a886e32521578609182e301e1577e07a8ef3882a472275fcebf1cb6049477955dd823e350430391592b5e1b84363852f116a576e29984790aa157663638532abaf2c940438beaabab002c0ba55d3872201341c755d1802a002c07755cfaa8e1e02ae6c03f1a95572e2e584ecab9354941a78fa8ab8f366c41e5367a6ce0cbaae2c2711c8d570e9de8ce6ab8319d43388392ab7f11e4a9755bd8d62151c380552f8c0654baaddc187030630c2adcc6e301ee0ca2a31d463065156de128817f074d56d68a3878eab670b04a3055b18e7a1e42ad7c6eb0dda1952ad6c6e30f1d567608f8d412b1b20ec03b832487471e341d19128a603011c02483929077567419543459c2e38241368e0681eb20ec1e6958d05c6048c1a280f522ee3ae474d40f585c620ec091958d068a03d43978fb906b64c043b3874f0eca3ec47dd8fb30e0a196c38f88cb119a475c45c93651c16379c90e84b52b5a021c8e75365816e3bbc246805500de499c7d65301870e03c290ed30116993ae690e8ba4870f0e1c6d94de7967e021c61d40f590760b8c09180f507960d149b24de19bc2379c09281291d7150f6a1e95a6aa3f0aa43578700aa27155c2f6483b85c6563441d840b02461cbc1a5951f292245dc7d48d6d019e515c15995af07fa569ca89883eab5f16dc6705457a8ae3202ad6cb612b57548cad355a99b2220f2a8fc1232b1a0b8c1a58ca501ea547c5a643e78c0e45641f355a787fa1092ac6c7952b1956963f287dd0389546606a9518a7f709e41194a5f8a5e14b427b93fa94b7296c52f8026ab472d846728ce70e7a4ef42d38553030e1602acfcc0704022d32acdc42b1da9565e39a859ea3d7181c8f55513a2da544c402558d9076557e3978db2aab3056ca41481981fa20649ab5547871e19eca3c55338fca1f740e155298ba6141a162c2c507ed20ee1718ba517662f5c2dbc6d90b6d175616c938f1022175441d850caa4f1094a91ce39107954560b79514aa4301c40d042d385660b4aa89c3512a260b4aa66c60504214ec6aa38b60a6d713fc6e85301810e3112721c417227938e6899941e8f431e840494e2384ee41826a8ce391c4609dc7214a07aab238347c982731f8d0e160f381dd0b8606aa171c2e3079a102450382e3046e0e142fd872f0f0e1b7436f9301292a3b4c6a88a3b2a4225526a8c35507da088415d83312a66102411b82f303d653646a886992761281e17183cd08120e1439782e3046e4c04a4a8ed3072652ac11083ed06ae0d540b885fb0f0e1b7436f86cf299a548c9b58a070b6e297a9b5c6cf0caa1adca6c9527084e20f4899941f277a4dac65b54d981c20bbca6c8026aa4f0ee45a685b716dd548eaaf9521aaca547e1dc8fa8a99b32942db8ce0a6d73a5c9129461295d4cc63e98130a53f46647de4387870e520a1c2d30117924cc43978bd70a820e1436e86df0d9e048c17183cd132e264c11b8267058e0d6c76983570caa5484a918fcb1ef63f0c4218669045e15443d991a1091a11ec38088b9253e3f02998c72f070a0b8c1e6823708123b4c1c994ab06aa0bec0238174a06f15447ff488d85760cc417a45b78a824f921c2d3012b3d0b8e091930105c653341c2834d075e0f3cad28bc8870b1024a4183872ac90b8ea66840906b6) (q (ReplayFast.packedGroup 6 0xcf4565833715b20acc3748ae307fe0d4c1f18839100a1fa44758815902a1e4418483a52251207e6d994830e2e207aaccc3d32b3158361128cc0a45f48bc9d781f49d733ae462583b51665343e0188d0eaa6757e4a998654aac701a4ab180b0abf701dc8cb46b78d6e1dcaaddc5510a595486aa49520a96b56eca5a4e9d9d3a312c1d88c50abbb03a40b581f4abaf3a6c70581251da9568e9a2824d0cf61e02ac2c043015d552600e8017024154ce68a8021024153c6293852109c5536636f872d0f0152660aa87118e220d62904c11d06510ea639e95b124120ea2a40c3d703c951ee0f48b88a7b35104a4191770d9e4e9e0ad9480a65b451c9de430d8ba244f40bf80f7074e4f64186530fa81a41e2407c2b3265917560c893fa886f203c21b929f274d10de407929f086e1754091930f17920fec212883d226e44cc9de8b8917ba44a43c682030f1e4c0e2e1817f0e6a03dc3718831a94632d221bc80f253e175421b80f510624c0c1ec8fcea61f175409184371f7a461c1a65303877a0f045b0521da3324d92630c417261d1756981880f28f64fdc9e0936506a610dc6d9871729324874aeb85d5103253c43f183dd04a6207459994d918c1526621b880f080603d40918e0b2c16005cab8547b901e4664981d30327ee03d40bb88211e014c0e4078333086e4c0c6a98831176656145c4544f903a0dba981c333106203d40bb8821260637a490e86e904a63c44a068efea60720c49948eff241b094c5d94821abea2c4a407c80f086e048c20e9302901f10dc07a880f19824e9c906841501ea312c091946d16ae021c6d9872d0e523ae441053a781ea2efa85dc2251f1d379ea3d8430901f10dc07a8123289e203c628834f19020894a4c90ba901f07ac21b80f50246101440785fb1b6651049d9872d0e523e3c11289ef191e55241d9841528da379c9d38b3e901f10dc61d8db328825524367841528da203aa27cbc9174a10dc41880f5044a101c7c793b3a766513c3c04821aa66304caac8820aa6751046d985fb143207acaee520d82460d249b2920ca74f057c41095dd17f520860c19532901f1c5c1ff840503d62ccc6308353076a057c1b98821101e520c8bb837d019e4e9aa99d5332251552621b80f502460d249b28db32766552461d8c6b2b0a2feaaa4d549044a3de2aa4cc452b462faa403c6e90566201a21bc267086d50d61fd837281a30ad406882d8a4f703dc65a4437886e20c4aa4927b253e03d441894411b661ca439684130bf607ac09195fb286a0ec463b8d9b107a569ab03c6430dc149ee4189549086e3ef4a208db30e521cb420981eb01ea048c1988427107a44dc899960724f60fecb06527b98264ef410091290f1a334c5ab8735074a180c2e1927b07ae0c3c83c560d9b661c5c213883f103a520c0ad835306e5581e20985fb03d657ee20c91652bb9579e3018daaabb70fec1fe8c76ab930bbc1a5559fa2661e32aa4c43710621074091920ba4163ef2a8cc73f0aaa1652a05d2252816009a29dc53b02614ec615983ff10094d9620292f29adb137494345d5a6ae567a21bc8311ada175460e8a37147651046d9867701ea1ca49b283d7276210dc36e83310caa1adc12c82a71a7645da21bcc1d26ca51046d986770e520f5c67281231902338437095190c861b1436380f7196a339c3a1873d0322154c21b85a10b4a55243b953b187ae28dc51d8ca501fa20649ab94f105661f9c1288c810fa61b74af386550d6e581a9b2cce5183a03d46608db316c2057ca41960b029e054c9b283b504023cf43f287490ec21f747a681c30e7a4ec491e8ce6a41746641a545d5906218b42ea481f82b60dca2eacdb30826512440f948302ca51048bb8db30e5219dc091920d06a6175460386e12996574432186c50d8e32d465b81ab0e861cf40c88f4c996b180caed92908bab48348bb94410d9e36cc33b81230dd21b8490594cb0d8a150477280fd0ba9207e38b920d06a6207c6358cb5169a567c1ff815f076a1f8c40e8372903f48341a983d30e2e57245fd8c2f164a0ffc159815f076a0dcc6b8881eab9320649ab83dd05661f8c6478b3f103a53660af83b506e5487e006801d02f1483607a95c918ed17565fd85d5185d482e64595a3185517561ff82b30bea03542ea4d6d906203d46b694410dba0b1451b8a3b1b6619dc20985fb03d653ac32a86b7241a482c20c82bb07ee0df40fc520d87ae45dca4194b11a760594a6c520b994a1ba451d94411b6619dc36e8a370bf653ac32a8cc106a633842a0812316c2487c9058ce70e824664afd8483241a582ea4194b102f157ee3b085bf2bf558262df8550ac0f0ab417482aa9adb20c41628a37288236cc33b85fb03d6048c39495dd1ad949ee386815524f535b607a8cc106a632041ff86cf024632941a582b322ee35b4b0342c5a88236cc20981eb082e45dca41843306fa0cdc19e82c4ac0f033c9c754eb882253aab02c41107ed580e07e8d2eabf3007c00c8120abcf01fc05695e7025d0eae1da83aaa73f1c4c2ab835890632e54afc883101ea2efc5e483b107f64e7c211560182b60dba90fc3b5243d4b4e2ec92d2abff131c058520bab621cf40c3920aa9670d4c1d894b29063461c41855f7803a03b225bc44d096d466e89b91332335144608f8510abbf05fc6a055938aa214aa418d5df2b26) (ReplayFast.packedGroup 6 0x51045e0471d8d7619cc33786b90e8e1d443a5871d29b2315461a963718a51c763a587510e8e1d4c35c86750cde19cc6618657077a1c744278cc5044a53643bf85f71909213e3a587510e8e1d4c32b86b90cea19bc3398cc30e3a1dfc2fb8cec8e3b0ef430490d721be432c86d90432142541c01e822508b6213c42888bf11821c7431a86db0a7a141486a8ec10282154281dc225198b410481d855f2079330e6aa94d9198a31bc66196378db243eaa9cd1090b2645e47b88399210d541ea9c90de9cc7395c2af8e62a24319bc3a3874b2c6138fe1348e3e9c5738a42488e2aa1f743ec890547587c651d2075c0eb2a0d476e8ed845ca22f150c2a48aeea1ab3e0488b836721a95756829827521ad447600b95d4a1f744742af90faac6b1004ac18430ac67233c318504da09a1244825536787d20f9435d85130a3a14649b35631880e1e02b17c18305b558b63c98db2ac571e5c3c152ef88120fcc977562986a653b29e8c40727a1471e2a591c6a98b53142135627875e1dc2b12c79528d5588e39795b0ac4317c454c520f8566483ca0f4c5f98be12b425090a2ac3f211c213556588225592a01c419280534f613c8d3ca4db00bc93654d988225362ae6c13d2b9954561e595149a4700e469155b3822e56ca161c6eb05854e6e139939a8f4f019c3d352bd80c64af2b0ec5a3184d586e5ea85a317a5335eb0d8cd70b622d62b0dc5b50b5e2d72b0cc5f1235f46bc30756178b1649da597cb2f0b6a16c462a4b2f965e16bc5954f57a1e23d5c73584a51d05293e2f985f1149d29162d48a490b462912b0aca492aba26aa82ec5cb0b86122a2d4c5a90b5e299a827c167209d393e727826b20b9207e30185968bc3178440f527780f2122a075c015001603aa717ce2f0c210d5e1108356950b3a94281900a86af0fcc1ab9276900f2a144034a79957616c453c50a9a5aa165262dc5f30be2316a62fd0a5092a42a24e8c9d10b5e276262bcc5f18aa168c62b4c5f8b5e16a462f4e4d8e623932729cc4508c5393612186829c97394c72584931c99584631c848aab6310343c34d5d9aba1842ac1c3ed07ca0e3a232c4650a65534630991b9084d52e600e800f01dd50ce10d9432a93b102417a94d105f151fe2fd8786a8f7172c27551fb880247ea705ce0b1f6609cc7c8447b88f61ab2a38c1750725201e4038a80a7cf0bc4a4a5105a99207e2878d3e721e212548825433843e0bd2a13d3e71cd6124c73a53e7894212b487153d98be617c466e53cb8be617c46564a858b6a16bc54253a79f520e6c7c853518b6233a29a0c05d24514cd653f85b115d1413e2ab904ea53b17cc2f88af4a41b469423091b30cfa0e4a886c5fb26f1420e8418b5d0b56338a841c5b10b462d7a83ac5f30be22f4a622c05118890dee204837aa0e317cc2f88a52a0c729dc2d88aac9a7f102c9f38391071e086ca6446a98d524aa469f50278436409a827c355268117ae2f58f7a801b00340058120a07f14fc66a503388124d42816c0472939409e10e82a49eaf43fc88684a11cf934866908d809e4b10249e54de5a0021a2c7f24ddf8cf24cd2093cde5024e3a840928e12824f049c0948dde9dbb01bc02180b29c5f1f848944de59dba3a540958de49c4f3b544a7c94f1f5d0b6e16d91289aa338bc7928e2704da09e46a84f259c5e09ec1388d509c4f389c13990269c5f38bc792826904ea3542792d07104d6397a717d03f205a09bc7174e3782de059c9124c4b989638dc13682791c8138de71682732055312e8278e8304d6420a622c4090096013c94e4af195e24164830827b1c6d2bc65788e5304e23922578c27304de425a52fc48b0c8a1562415c1990b82165a413c2691ef1208630887e10405207e2f3853290173d5c72881af1e49201e2d88af082970cfc05381450a42052a321c10f29510f8e00b800b02f50ea6a21880b283d0c3636c880c85630f8c21b82b1080a0c3457193c327fa312c64e82530dd210dc5718a19143a31dc40d881711ce56c466986031b6651048bb86770e521b8432186c504be418c0a0813314bd0c36158840507c610dc403882127820d4c55f83b315b21ba412983a915fa180c1868ab1103e0e9c0c194271511207e374881e861b105c186480785620f8c8198d61080a4f0c622920d03d220ac41383b30dd20d4c4038253075232441ea85c32a5a41d46d9943328813ae633b86e0904f3ae4413482b98d632c436c9483274e45da413c1e90dd20d4c4038253167e060c1d3881f904e20ac40e881706120f7440f520d97f6301c615822507fe206c15986d928e131165f58c3b18ba31140f483ff0db21ba4a1d94b8a06740cc158480787fe201a819c43707c62afc9ec8aca9043039c1a081f523060fbc17982f9009a501a158c2b1177d206e3749464856358549fb82b107c658549e08353172a0ecc5d99583241a0ea45ee8177104254c478d42b187c62e541d996112c2a2e94112840727660ac41ea903285632e941ff8b95044a0d4c1d98d61171251eca3f8b13082a04440c182b1103620841b75615ac2235841a0833b28ff2e245d28815176551c6a3882d48bcb177ca3f85e4ac27120c2cf5611886e2a721f1c3d307c5583e3748f4a9ac3181c20b8d6087c70f8c05c5599a30a55ea40ac6e903d20d4c9d882b311c61f8c40a43e3886e0d0cacc8ab103d2))))) (q (q (q (ReplayFast.packedGroup 6 0x20164028445088645fa92ac4ad2af145fe7398e67092e39a2739c4a3092239ca402c4ab22fd086610b82191009476e8ed8d7b23be3ffa8eec54d23b948a6222844323e31af405684e8a38747c48e184430c32187c6bb9158a3e3110c7e951df8c3a185c8ac51dd888a111c303810f0a55287648f80f51439250e29e8a590b5615244a180a9121d476e3108d8f0c2a186c8ac51c388863f828bfc445088612c424f90e0a2df159422e4f678c72581a467c669007a233c7b3512180da4a5a885c1250119442602b812909660242883c059005e06d413a809290b702f4092885aa207409c4e650fb8aca37041b4917e9c9718043134c5f98be392a823c663208d15d687d90011fe612647f245738ae63d042bb8fee8ae715d42b98f4c9fbb3f74782855f1e253f762b185611fb943f60a691dca1f743ec7fa849d1fc543ee25784971fcd424e856827721252136247884d26d543de01e845a9ef717dc7bd4da380d6368a87ad1df22de470a76ec4c702863b72873c063254d411e01b9046a1bf018c91450db8aa6223ca4d41b983724c9286bc5711a4d435645b91d708e71a2c23950cf80ba00b40dd8092a19b21346e050cb8ec210c285bc04d26d942d60a180b6a15701640da9040a10b00c48e65081a516024a3cec79d113541fe2498dc0a0f74d74952505380b604949ac504d8266485a825d29b24e50f161e2834a8cb319644575049805604ac04850478a0a1162820c4ad26f940ee92a8f6ea06b1d042ca4f7b880e58aa7bbc06d00860a0c0594f718c3616127b7c65d092648aa7b4c40503e93d9e2af86670e453cde34c86be9d870d1413c82731eed3b0630791b9083d3aee37491b09d2710342fb94369ce3180420b85d09ca3060c10083b52b49391e33591da998700e433482348eff01ac02092828d371d2c34d877f19860a447d34cc38e961d44728877f0d3639c4661828b210e12ac7234cc38d361d2c728877f0ea239c46618e209d1746849b44e71a0f60a2c8534e058fde4da23bfc74b1ca23f843a58751027e1a6c728877f091a124470285931fe138163a58751027e1a6c728877f09560e6470282a31eb51dfe2468e710efe44242c983991ee139c615190b89ca31234770469b891a03ac34d86be9c6b555413782691c69378e1b283671e6d330e25590b88eff1dfc745849521ed1dfe248849f1ce11c764e683b1139518d614b86348db700bca8146bb836e15d42dc463585ce4e42298c4df0a6108be34b91f0827f1d2c3a98fce81d71d4c3a586730e3a03ac36d813f219a1244865413f8e8e195c33a86730d7644843bf8cc3027e1b6c3a5869b0e3a03ac8268c53117e050c1a6834f05fe0b1c11784910c6908be87390fd06ce08bc3f687f91b9654f483d4c538946125c87348bfa1de124488146db81d6330c38e86bb0ce61ae43a9869b0e96164c36d953d117e128c84048bf9ece41ec1cc90ca8db704fc66191210d76050c1a68c53069d04fe09f80eb0efe1c7433986750ea61d1c3a5904d1fc2124486686359eaa442a09fc69b0d76330ca9e86b90b261d4c3a590691eb60e6485040eb8ea21d2c85c874b0ea21aec3bf8cc30e3a03ac0a1862b0c6a150c29c8c5c81d71a6c35d8cc301d654f435c85930efe1c7489087530ea20d341a78c530db604fc86746db8a8e14e455c413f9ed20e6483f40eb81d61d2c3a8910881d71d2c3a887470ea6195c35c86750cde19cc35d871d198643dc2478e510fe222fc3f988c101d604fc31ac1431fe504fe3a587510cea19bc35d912119861c743a387530cae1ae433990f7091e39443f888bf0fe623046f180eba16a42dc8509035091e0d9c85586310e3e113431a86db058e0b4475d813f288203aa728c74b0ea21d1c3a986750ce61dfc87b8e51206a00f48509369216d3946661877f0cde19d43a88e51028604f47c0910f04623b0a728c74b0d7644846f1d4d9069d330e33987510e96330c87b874b0ea21d4c35c866f0e3a330c86b86bb1ca2378c74984a71d153a4e73e849521fe164c7b4839922f241fa728ce85092a441c2c98f6f073245e48424de38e961d443a9871d1986435c3bf91210d7619d432b87471d263a1c7168367007a08cc72887f10fe622fc46086310e3e113431a86db058e0b449ad8de29d271d2c3a887530d721c7466190d70d761254a9c4cc38efe1c7489086bb0ce619d435c86570ea61d1c3a58cc31d823a4c71a8e651eab00f42af83672c664da2760c74b0e8e1d4c32b86b90cea19cc35d91210e3a1dfc7388cc3893e12ac82590fd21960704017836704661fb43f987f50ff223043de871f0c663f442c9917920f60e6402d808d04aa048c17f834d1ea9233e467823298ab3dec7c9826b1c19314e15d86bb0cde19d469b851b26ce0bea61ac03d0469213e84e855f211d1dfe38e91210d7619cc33786750d721d4c3a387510e9651046aa94d90efe17dc4278c3518a631545df83bd207531562a185af21f6444485c90532baa0b449ad85510286378a629cbbb077a08948214c35986a31cc1de8fce986b30d46458c710b5e0ef486b4c35889a30d41de8c770b5e43da61ac44d2195213e4278c6d18fa320463d85af089a43d48628367208d213e5e2884f0db232ec67082250b5e414a427c84f089a32ec67082250b5e4142427d0f3209216bcb06471da24219bc35c874b0e3a) (ReplayFast.packedGroup 6 0x47246a983ed070a42548714e798b9613924a1c89f0c1d185e1f883bd0c2e250c4eac5431cf1250e4a1851f1fed250e3678449088a4844b1246178c9a18fc22280130886250c37089d509ce185c7c0824b052a42bc73e86f1215939f622490b08c2f193431f86e11286185a4eac94313aa110c22284e51b623e04326863f0dc2185e3ca801308860084a20911501e639f430b8ec493ab1d8c326863f0dc21d74b184943888a112490891c313d627544a151c3888a112429680f7088e14a430389430b420fc41de8a3b294226c629e89b093d70fc448783bc92870fc41de890f0892111c222852d2ad2110c27283f1077a04dc4a18fb08c2f0b444f543f188921114223883307e2185c310852887e311244198445088e0fc430d92a0a19712642598e6687e311242ba8f7b080e20cc30a915907e2432a727ce4f1f01425e2fb92389f2f4164136909694b31724419463b82f207f230ec10d0c39147e32694f2889318ec2ff84490bb2147c37183bd13aa28ec2d091ae93ab193431f841327fa1b843c387590f09147e31d85d90bfe0ef428f84490042243c8e184131b3e3ffc3ac95651f5d18ee323864d0dde147c22284470a563a0c18f81111ade45642fb91c30779147e323864d0dde112431f84450036004c221851f14b218842a5861b22b20fac6b794c70f0a18ec04a83312986275252cc3bd14b2147c74191c294b3147c29a86e30a9e0ef4529cf9723611126371864d0c8e1bbc8c38833077a1e3c47487e91102369c41983bd088a11244d8912902fe207c52c8a531c7b17c471e52299b4e28fa8e1c90f0dc628ec8d8517f8a7a46c2487c53d121d445ea7e92c6a1ff53f46b34f978bde28ec0f59158921315242a189089cd314f488b4a73894239a2535c87511451f862d587e11acd258e1128962949b057c72847e18fc2183251dc5f313092876012960a870f5104326863f0dc246649fb94410c9a18fc3709199004a02e41c3960a93e71cbc3ca8db293bb4ff47cb49978d621c024aac6071d05186622284490b86181430c491f8dc258921dec997082617ec1de864d0c7e009400d80130886008453593fd22ee27cc52d86e10db251043c38fd91f6a1d5c3ac844d027a05042768a4c877b247c21b8795123e2874012801b0026110c0108a3b14e60efc1de895513ba43a4526854714d6296c2a890f1889a3f4a539ca3b132e109c41e91331d06180c9de8a72a1d3172c91450e3804a004c0bd50958e5e51e27f6c4170e4d3e5e37094409eab1cbc20683909d13213c84a482b8c0a20aa743c0a903cd3a0e0f585fb22b139f687785051d8939ee1e68237072539e629e8a3e921f15244874e759c4209ac7d34e6b82fe1cd42cd4c55aab63152715ce2b088a110c30786110a6a1394723c943148938f62d1860e9c5729143074d778a7e1842686c17f2251342639a8d089a1717ec4bc4d079f2e182a476c17f1c5d20ce2ff8833119f17e4a1f48339066000c4bf48338bee471a37cc5f7088e11240f686f8900b105c9c346198332165a2d4c601053b17e43134003853a18640018805106611142d484a91fcd20ce2218491093a3f5a402c6470c7e110c298880509223eaa402c4451f591be630085ec8d8317640fc46198c32400400186c105463ec230cc6c308861862361c4451fc91b062228fe5091a191c31f86bf0886400430cc4931fa9000e7358003093e39f22d4c44508863f4223bd0f1093e12d425590e48873124424e8e6c850b00f472340039cd6000c4028619088a12442548e770e8e34242d440038c32000c2b885a91cd5000e1428e87119e299c402855d089a186453985f111da110c22294271d06199c6bb85351cea342c21c869b236e3a2444e88a30d2a1c1443587b300061b0c36086f88007214c44988591066000c23b48cf850a110c22294271d06111422486030d361652142c6190b52111440284911cf218fc323848d088a201424884a91cee1afc2af861914d616d44a483d71cb20a145168d0d1a0d0a161338445092212a473b844307621a6c73d87050736233c71e82851c5534361338445092212a473b848d0c8e110ca858f551c5516a62d48a730b4a29aa684c44508924c52683c603088a112493f8594900b110c70746199a1a3424248849f0886201468386189a13343440284451fda342430c4fed9a1a39f6221844509563f42735c445088635e67ea8fe5092a3852686cd0d1aee186630c93f09aef11142218d771cd639d42478e7c9aef11142218d770936129c8714d77888a110c874849521fd3436222844329be343268ec4490c22227489993bd0f1a264439a85c32475187620c913c8aeb17fc9a54497888a110c24b85751a3a35e424791da8aeb35dc22384490c320a7430b861d0bd90a76222829d0ae9186622384490c32187c2f64d77892e11147f8917f0922476c8044497a38611142218fe11fa235dc24b91df1fa90a7624686470c7e111493992831fe21afc3ab82670d361d8c3b28fed1fde3f947e087050956384414e8f7f06ce233a941d273091a191c31f849509224a0c8048e210d361da481186bf052255f2941d2730922125424686470c7e1a6c3b187651c2a401c7e286bf05220e6c7cd5273891a191c31f844508863f847e886bf0d361d8c3b28fdf1faa3efc24f8e0f05220e6c7ca517f888a110c7f0848f1fe1)) (q (ReplayFast.packedGroup 6 0x41324d3c05b27361b6a09cc13929ed267e09491e4932301dc1039192931709fc8bc4985852a3b724bfd377271925e64bc8e110922383a4bcc4ab093e3f424b5c04508c525560178059012525360a781cb008234d24a4c3b1083d24fe1dc9346927701b414881d8926306c458c819116a924266ea91e720911b6e02d86da90fb04f49314873853e42d2361c367141919360a9915d07ca07e230cc3bf21fd11262a491bc888f120c8754445844a0b5a221c00301c63b421decf3d1c1a06bc781401ba106006a1c3c0030cf65352010c00f2481006e6728ce70b4e2d82009c6d91749000e1c383bd20e2006c00185cb002622741c383bd0892111422384430c1e184429a84e52ad2391a001c013113a000c1c392290779004e222801b22661e3439a913710fa44a40bf957b0c32000cb0a844500360e1c1de91330f1a1cd489b887d225205fcabd85cb002621cc4c8857b1fc9004e00d90e9088a0e1c1de91330f1a1cd489b887d225205fcabd90710c9a22a442380130aee15ec36140138026008400d8425084e0fec1d7863f142d1b0e00d85cb0d8518fe39794948027104c2fd801b0c7e004c126824b02da1cbcac895b0920b084c335803d285d21f68998619120a186400d80031356172c8998d090f19000e43e801b0006170c2d08387077a24244988613113a24ec89b820301ee44cc3c68449088a1cf4ab58dbd132124ee0108387077a000c2d0801b0b8624c4309889d22661e3445488470e7a569c4f64931891a0e1c4ea83bc924b0feca104909800616841c383bd0c3226dc4dd85f1106521f600d80030b8616842468387077a18644848613113a44cc43e8905a77a26ea43ec387077a000c2d0848d1212184c44e9137040603dc22484452b7521ce4c585a31321186630c8387077918662248447088a181c294853512aa28ec68e801a892f0aec0124021892e006c01080a9088a110c2a68e788043008400d8a230006170c2e483bd145a28d42a185c7236d15d643e8872892f125c1de8021145a17c4482801b0c3228d42e185748c33008451686192aba269a30cc0210036186451a8497077a24562f8890f8b4620ce30785c7aade227224bc01b004220cc2e38497144515d601085490c22227489984451a1615d46be8fe522b2180c51a8607134e1e342bd82da8aeb008400d8575134e186451a85a3145915d60108449088a44dc899820322521e3407b817f0aee1cd48758a34870f296400dc01b077a20cc8ed801b077a11241c3401b8aea006c49285b11315006e50e85750b4224c400d890f081617ec74187870d9e152447886110be225242d5860314cd23c62a4889d114622a489987b3108e1e3438084270e6a1abcb13401b803623c42d8891492631cbc50e490f8aea008449d85b1145919462a494d08aeb1944010801b120a25e474185490c26227489b86030c0e15d23f0c8a9108e449237cc5f12375194600d8651113a22a489988470f1a1be474191250c061cf44a646f9a24a2492328c90f0c25187637491ae86570aec19a832a8a230fec28845cda26e44cc8948e6b0f1915d6010893b134e359c51a4511877e108a012c4192769006e00d80252c1617ec9fe851087e3181430e401b87e20ef400d848d000617342d08a3b0c1e22748998449088a111ca0f896b0c06044429943f1892e006e012801b07e20ef441985c50b7624fc52486f91356068c0c28d5923be3d3a1f8c445088e15d41f8893f1356194429a8a3f0be6369c3f0889d1492180c8804651935624fc2248445004a006c22385290a5a180c08881a3149227f40c2960e87e31114224854d0a5a044407b84472ad241c4326889d226e44cc10183f08aeb181c2ba464d8c1e16847154575a3ba3a0c4bf45118c9a18fc3709622870f14d42ba432784ea343a010c021064e0d04443838687e3507c4cf43878a2219441f883bd070e184444e9133064e00842248931283e4f544cf49318a2219441f883bd0c2222748998985283e24c24c2c5110ca20fc41de8d65004124c689b8445088e24c48808d670c06280a328c32700420fc41de85ef0be636f44c246478af63eb2288c3f1077a14f41938445089214d4296811101ee0e1c4d889ff226a080a1c3cd61064d07560ea958a864f0c9c1f883bd121e14441c384490c9a191c31f84450ca254ccab596250d9e4f944b54327864e0082288c9eb0a22294c374838712d5294e1f883bd0c0e294a288c021089214424b8c79524390c9e1998795064d0e1e3ca838692c71b3c2fd962492bb021c097491f9f4a406c1828ee68c2f039c179451f830638ba193c02108061124323841505765124193402187e20ef448f8a3b123e008449284070c7e00940098617113a44cc28f824f02e625c4a0f896b0f2a51244c5895d02be258c78c451f8a3e3e5a30bc3f1077a185c857c5350c21425644f86109f2f1e546aa491f8c9a18fc2fd891e9ceb54ac13582792111388e73a8f8e9bcf4b241fb47c98f923e5c1348e22870b3aa47c482d1202500861ea8021070a101c3ca8a459bce02e2010ca45070a004c01080ef22ed291684a83850c2e14d41f883bd08921934323863f088a111c32890e91aa628eca9985330c062914306889d2266507c4b550ad880e480a84ac40722d50e161c28e7d8f2a0f421c2c617110e05040a1863f004a006c203917707aa) (ReplayFast.packedGroup 6 0x4400c819908f202d2506c33f026e4ff44ad89cb843a086c1a2876518a92366087854f11b1249e41e913722663bc2361d57d20451a6e1338641043a004400c821b14b20f5c4d995ed204e1af4361846713960e4c0e59287124e1d2c09f869b207242fc85391732171272e10e87570e8e41a4850839b21811b0e52c83d72bda1af4813826704363d64361815b13963d7c3a58f5a939728344e581d30edd3d663ab8fbc8d8729641eb95ed0d7a086c7ac874b027e1a6c81c86c3217d3d6652c83d7204e087478081cb124d29667ac8a589ebf1d9c3b195ec94b32964011801102e625147804f5b9ef23ee47dd8fb11e0219a4382856306da1c946914f5994b20f3420692029e3b3ed47ac8ea694b3004400c801f1e3a0f343978a589eb33d7c74d4f1f8c9e190420986e10f0d3c76011960a9de3080cadc878e9bdb087410f84191bd927861fd83fd13c1254650c8951137e0fec9a34eeb8b6234724a2c921128a261a6f1c5fb03ed2836850821d1eb60e6483449cb843604fc34d8a0d1bc640e21b9c9cb06e60f94110821b07925152493c927133640b47a9499b874a40cc82c4927a13e40cc7ac43739396105c1b98415133a266c78f89a11dd626640118019110e068449383b5043a0f4c82c95ed1ea642741d28747213d3bae10e821b04a608948124ecf9dd63bc41d28ece86e73c7c4e584151e3a277c443841513ee24bc0c183730fc644a21b9c415076a0d4c1ff881d06e6056ca4189669e3b1e549fb80230f2a582c4af8f1d12d93e8e0c18f4e9e430d4c9074f1f8e2e1e546d989cb082a105c4af896d12ae259c78ec35303d24ec43f193f7040224824e5c21f0442101c4e54ec38d9e58926fcc0110046075c0b94ded821a0c926f5c21f0442100c4e5cd6f07ed24ce0f6841723d506a60d48933139637b40d489331396190410e801104360aac35e84671bd637e47e585651f7d37e61b2896c9bd73e2c2b28f7c9397087410d895b18aa086c10e83450ed2272c7c585631f05272e10e89cb1f4609ac70e49cb843a086c1b6856313960d143b48f9b04d63852499c21d04363bfc6f5895b0436087477f8efd1e2637e41d7836705560e6c4998f150ea2079a6fccf031bdb0f5c49041a9843a251477f89451bda256c10e821b1bd237e41d781a905561d441cd8f149bf3068c6fc85b1132537e64a28f031e161d9c78b4ded843637ac10e8efe9bd73bf41358de89af3006401181a692f325e46bc4a638c92190410e80110032086c05986bf068b3b0c1a28f9d04d63e12232d1a908c9290678f8f210abe3c724d9c0a7204d0eae39e83aa8347068c4bdc79327b525160af896c9223061483841a3a822171401185c92c1625eca0885c90046582c2e28011003202c40d186490b76122c320846702f2248410d896d02be244478384951e0924466f88def1bd6124c6fa87690eba37b41b38df88347504401185bb002217240bc85c50f2617dc00c821b128a284452081a31366365c51483bf27ea02c4488808924621d8470641a394c6251400c80230bee07fc0c281a327ea29044a28011003202c448880891bf548960449534a42f0d2c10e956d11f948563c993eea42317fc2a58622a40700440118221043605d41c642a586960a928fec221043e07ac20983f6904f209c7d44ed781fa3b5a8f5c40722c9479e056954c9f6b3ed47afc2d11ef13d5e6b482d11b013bee4af80d51301209e10e821b104e3e421d5c353075539ce2ee86cc9ccf399c7008f5f03763bea733ce671be606d47944e67836206bc72d447781ea2bca21cc4771eae39cc21c8e669bcf005400580ec9b2f105c30095751ce2365c0f6840727a64f440648de6a3cb53f48945159802a002c8ac51df8a12174c2b451dd8be614fc8de51db821e4b428e7c419021a0822001c4190005470e2fc8601287d46dea97852d02fe1b8ca80516b8f26514a8aec5fd287d45663008a2d020e082a89fc2872a6144d6a52812ea1d310142fc93a921d207e288ac557033a1662882c01d002e296287bd24f001e4742874ce711da2365a871c479103d42c62d185530c1a4acc2b5438785760c948b1838705e5045e15d80e1022e5182841c3cf03c1238622685068007180447080030ba13ae62fd94411b66391c75c5071ab4a44a2826c4a7121140ce1ce839920cd40b67ac839b1ea13cf621b891a92630d94498409f8146027c013445ba29e48f201bc03708b53c6632e805b04e64e548204edd8062129c02d94be9da3030c02380029d2f44f4741c3e503f539e6206872f2b9d39ae2fb8601082607e49d494b111c2174406180029c8f1044a7594d90f0a1b7432a417d8d421e14362817c9c6f19ac2b090f69c57015c015910a8b074f242c14d3f9ffa3b9c0948e1e9a3b17c43074d11880e53d2687c093242a473a685c6a51a2104d609a92169a13012c6ef84690cfa1e1a001c003227d299e001910494b3000c69f4a53800640ca1abc00306ad29260018e36947f000c8164a3b8006532251ac003281528b600192be9447000cabf4a1d800656ba50bc0031d2d280e00191ea93ff000c95149fd80064892089c003022527b600192fc93d7000ca5749d5800650724ddc00323f905f6001817c8cab000c32a40278006009a4dbc4a726d526c6346805b0cbe09d401789b101260ed498993929363197c93049ab85de))) (q (q (ReplayFast.packedGroup 6 0x2486461883d07ba10944f182b3059627ec37d833904da273248dc64f0c9208748f98fa0922f0ff44af490b891614b2480c2210436515247bc3530ba902ae7de88f707ca0064090864f0c9202ac6f686ef12023ea44858917138d240634d89010e5e1c72480c22104360ebc34d838f0e3902ae7de88f70032048448089cd0156245e10e821b0eca1d6c3b3874f079a3d6c15488f31bf102ae00c89cd0242440c4d980ab03463d7c49b8a1f146e16d47d84901843a3e4447b8121122e240448d89210d36271a490c21d02220ca437183992a01246e34d899892033ea47de891711ee04843ad88f31201245e17f864f0c921bbc485c6e91f6d240610e895b12ce255c08883290dc61e3ca8088eb0306211c490842313660f2c1fd896c91ff179400880230442086c0ba8f171a8e251247bcfbd0436087447b882691fb087410d88f78eca4752479c5fb27fa3c7a00cc795080e087c11080191b1e0fda00cc21d043600647d38f8f04d23ef42148fce803304849e7864f0c921bbc499901d0dd20064011899d138e0f440d08fa3125d23c610e8fa68bcb0484327864113b910ae29c90f082430dcc4798373024210ac0d1891a88570dcc8fe841511fa1ba42fd890b0a7a1792090c37323fa23c447e8901034610ac20988f702424a7a47bc4130bf6007c6cf412191ee246c10e8121121650cc7c8853d0d9e26fa478c373034610ac8fe864f0c920bfc37495f90dde482c7db8121242d21de8a4941e8857068c1b9890123fa106447e948302b6104c2fd891b283e238c40e842b0d9e1e1c38b872f11f223fa215d3e50a7a242a1b9c37311e221dc2158a0890ef1cbc4a8442b92a21c5c0d1837311e228dc215948302b6104c8fe85fb02460874011821b003e0d6c5128d9f13425104a1981210832245c4fd834d0eb61d5ca0f8a292c160aac4748877015a293a4d0c1a306e623c451b85f30a92254421591fd043a1b3c3bb8917134a369c7178fa7113a0e94acf495191e20dcc21591fd034628dc2fd84130f0e1b3c48b8db312a222746d38a2492a323c41b9842b23fa048c0d18a370a9245dc0678a55134a104c2fd821d003e44dc89989511de1245e2a4841914c523e61d88353286923c621581a311e203d450c83fb084a210c3d987d322ee033c209821b122e3de44d08a0511f204c24d0c0f5143227bc112869b13b5245e0d1891702463cf421591fd082617ec00f89518242367a48bc12303463cf421591fd06e627da47cc07f043a086c7bc8f91286609ac367951f13b523c6215841323fa068c110821b11f2254494f81210a9250cc3678777122e26b42f991bd1b4e0fec47889a10ece0e3a48bc9170856104c4a8929f23fa23e40d1812128661b3c10e8f910a9226fe46f86e3065203dca62839b279925462158413003e048c2fd8d9e922f23e421591fd06e6106a47cc42b23fa106447c89bf07fa152448b91bc91f310ac8fe8419034626fc4a889de885723e48c38a6f0856033c52d88f9043e086c77d89810822369c17988a90662211c6c3895a885729bc09181a30022087c110801f08560fe41fe895f01da345c74d8eaf02420fda215ca6f14b6152421591bc94df0dcc4ba47b5a6ae15243da48f994b623e44b34a5b8346264a390c3fd23790dce1b9879522ee048c327864114b64a7c37045e59d86237a1b9c72114de0dcc19b8407082a45944ad87950bc929be20a83331bd51c86499895712661c844b381232bf203f4acd8ee88e431e5439049c99ad634bc1828d848e43101c8b28123126657e400880190e42179421984311a4a33fc14f89c92c062662531d3e513f5296ea20872094b30fec2244a5593f628344d24a0580220064011801f0a92150452d49f7883227dc5024a4f945216bc50f4a3187660edc5044a118442086c944445b88f2116a2dec5bd27d20664a54851d0b352806197834a83473a4c0d149f78f2628dc07a86e92be228624dfc9870be247f420b8a290bf615244c385f1283e4f9447586cf108e588c21283fb1421261e2a48eba92a34ff420c8a0511fa245c2a484490c220fec45489f7108e5244892892e922f17c450048f98a923aec215c5f1130d0486215841b0856193c32491f3035204841f2801100320cc418d89bf11f2240447b89cb14c6361caae92f5107a254448b49bf802200644df89cd134a272c53185492aba4bd45188479149e1784717817f103d26fe4df89991b0e21144408da7135927461fd91dc937f088410d89bf075e0edca2a871c937f109c41e8845226e220496385490c22184c2d085f3137e254452a49bf94c627424a8c4790b9904864df8a37123603d450c83fb076210944a8883d226e4b1c53786030b860484198831b13b636ac53184790bc1048648d89bf0032007c1a68121140a0f5c76b4a0da6ae03f48b041a98c9e19248f983e5043e086c19f8335141a296417d80e7027a05043c983e5043a086c0d48c5b1aa21d6c969878698b7271c4ed89d718b62766374917e83530874008802304361d943ab958302f631540d489d8a01b404c7fc86f72019409e37489669f97087410d8fa11f1209b48064a5994b20cd4215841a9f6b07440ed85989eb325147888f0d0dea3c2252cc2ef0d9e283419a833f0c9e19248f98a590a6a050c9f289cb138d296696886490032008c0a3852d14b2069c054848a94b3) (ReplayFast.packedGroup 6 0x401c77386351d5a0494531807d0b3615cc34f8a871bb2051a1c0cf15078a002c038806900ea01cc7a68e1f1fde3e940d7802d07023e347dd829726764cbc5279007134a127c53391e3045d0f161e29007149f1d8c81143c5878a3e345318fef0a4a3e940288f15149e387c01681bd093e3eec14b933b265e4d74533c05b1b1649d40478fcd0246453499c4a63897e4692527c8a51f750f1678a83c51f4a22c67668fba878b3eec4528e1f078a3fbc25f88c70a4e147480d8ffd0de640546ca82a11f9a293c1cc84b113f63d321e2c0390ce6001c7fe84d108c1001e34b8fbb114a387c135800709364e5a1c0cfbb114a387c135802f0ce6002c03880751e9a3fbc6e3900709aa119a003cfbb063e403c4528e1f07020a847e68007091a126c2588fef200e231c2c58a5a800f0c7c8078fbb114a387c1c082a11f9a278c135802f00b6024c3dc87b723424da480f80071e2a4dcc25f8a54800f0c7c8078fbb07020a847e688a51c3e00bc02d826b13c6024c3dd80070f7246841b28ddb04660b1c31788b105fe0f1252ad2eb1fdd293e7dd88a51c3e00bc135805b13c6024c3db91d70ce615c41178fef097e11824f1c1c10376401c9358f1487033eec18f900f114a387c33989e3070212fc26a8fef149e34cc78a4a4f9f760c7c80788a51c3e09ac803805b20f50e0618f900f1f76229470f826b13c619cc55b812b07023ab24f1c49b09623fbc80392450ed23d344d3c3991f992296034813705464c2a18fcfbb063e3ab406181331ba6278a18fc0f71b120c7c70f84b302561bd44d3431f84da1a3432f8fbb00d204dc0228a551fde1bd424c901b063e298c52788a51f9a0e6498e8f4d1e2a053c3d34a4f9fde12647dd80ad149e3f34978902294c701147dd80b301620a7c5278fcc94b70e647a64a4f84da1a345274a55808a3eec09b806904da1a3429384c1203602cc05886f3053e40547e6867923c2401c2578a4fa63a0e6478a81cb1e9928c628e8fee9453149c7734a1fa596405250cc7691f99282628d901a940b4da4501c75d203d25364a6885921ae08ba4fdc58b200d27de13d8e1e93df4b7c4fd901a862f401c13386af091a3f7c4f78fef09c6050c4fb8fa525be406c18b89fb9f9a09dc7c68d450de2405218bd2df20361a2c4fd80411e2a212442591d706223b9c18b932893f74c5c99181ad03ae3d3499285611e2927de345826704da09c47c68fcd0086351414c9323202a407c7a6855f0d924c9442c81b322f63c5482383831d5a0b9c99049ef898e3ff44f08fa504da3e346a289e38dee40524f0d2df13bf1bd480d49dd84ee3e324edc9bf05fb1a2c7b782fd116e3c548eb88ff0d923d324dfc29f052a0a247e68f8d1f4a0e6499b917d1e9a3c544a688b8936724241938ead135b3b4478a49a580e201d42b949a1837a06dc78a8ed11e992676209947e92db082c10485d91d05257e02c81b72496533a4abc031209525461b481bb1651225e007800b034d1fee44b925f1b811a6634c950a860b0c1482987fb1b9524ee8498f80926f0f3c7aa493384f64e021b8c3fb06e118661fd8618925f00ec8b7492784f642aa490c4a524a91c76518871c92370ed4b144901881a240247fc0411b45230e3029114902747f4735480f801e44123f8c4e112750a3614691208f87126487346ff8cd630d237dc36d1985185eaba948c87cf07b41f343a187fe203a1cfd1ab1ca50e162058a6686e70feca59430188325672000c27500010b3e1108a02859b103c30b42c9924e108a05fc64f0c9202ac8f980be81b702a447f40bf8156246c10d901d1f1202fc7e582690eca3f2205fc121015640740d480bf1c3604f475481431ff20b2409b8ee5017a086c7c4803512360e841678d8306e60c0406d82cd105e230c3f887c301b1036e01a80da8617086c1c289c305464032164c64f0c820e7a05fd01d04363e241d08121015606a448d837307ca193c3208011003e09ac37f8019019e45dc4ba80cf22ee0484055891b04363e2480e81a9017e09ac18082cf1b060b2205fc21b1f1200bc055891b04d640741d0812103520dcc32786411dca04ec0998ff91d520c2c05f839f8a0624ca185c12101563b94099917706360b3c409901d0352360c00c830b13f60b261cf8917105d02fe16480bf01b7036c8e9439f84363e2401780ab123609ac80e83a1059e204c09081a907ca0f841ed842510861ecc1cf8ee506160c6c09989df1d520b4446186fb0fda1fe469c439f84363e24135901d074204841b9864f0c82004400f839f0dff3aa40a08ff90dc203cc80985fb29061e1c6da8fdb09fe3b721cfc0f700fe407410d8f890742048406781470a6a0e7a1d0c6650cd20e84809430185920c044e1833913bd0e7e10d8f89005e09ac80e88c3073e1bfa461c2310466404c1af83a18eee40621cfc7f50f7a4aac1d0839f091a128480d8f4b0b263faa167c121203a06a410d8f89123600641f28809107a230c49082cf084a278c49786d9144924be6c1821b1f1240741b990130df60b6437e877704da033c01a8535203227344978fc9053e386c0a3805b096603dc9cd8090925f088410d83af06ce0e3c50442cf84363e2400c864f0c8224bc4f182cf12671b84809492f8242193c32082210436245c21383fd13c245dca4183af071e05046da86e113d23fe47ed84ff2025)) (q (ReplayFast.packedGroup 6 0x2d40258fcd00c6403c03e8fa5046226c203ec04b1f9a3c5403f8063201e23543fa87bd04ee04e425e8d8b1b7223247a69107233e01f40918d3f0a263dc42a840b59f76018c807868b0d1a1a1c7f786651f49012e7dd8063201e012c028c68b0d223fba025c1391f76018c8078f151b16012c7d282870702387c05a802d1f1a0144340898b05024b347f7807300ee3ab42508ee71e9a342c09281af078902d67dd804b1f4a0a1c09c83811c3e018c807827901690e0602284d703b64d2205ac139016a1d8480f40b59f76012c7d282870272018c80780b50702387c022859c87030a1c2508255a2f23fba05acf151a46468445c80632612403a025c063201e3c5410a83811f1a09b412a80b51c3e016c33f804b1d5a21f480f8d230fda1fd43de904925563ff477392eb146121f63b081388cff0e047c68063201e09b412a865f1e2a19fc80f91a71a4519fe33e8468816b3c5401c81391f76011426b9251053e4b3c0ed92c3016a21f44e9901f1dce3d3402a8ead1a4602f487e425587023e3409c8fbb00c6403c1188e1f008a0a7c2ce4231891a018c807826d04a2016c25084b31fde3ff444c804b0a363ab411887ed0ff219fc12a4231827208c468f90149133263480a889905a24e0c756489980c6403c1368f150072094444a87ed0ff2095428d867f8a3a247a1c0c381091a46922cec48d03b602d485a806f1ffa12647f743818d0204e4031900f070209cc8f08e1e87033eec02886810526092c6c5824d2672368480a92cd1d5a19fc80f813900c6403c78a83811c3e135c0ed90b505410e0632d805b00661acc45b88bb0ff21ef412a809301224aac17f81ad035e048c7738f4d040e548209ccfbb00c6403c78a90070272387c25a83811fde16747e6869111323e34028867f1316407c7d2865b04e64aba44cc063201e3eec1c08fef0b3a3f3434890070272387c25a8f150cbe09e444c92af1f4922667dd83811fde16749588fcc8e631bd47fe46918d1a1a1c7d2901b00f61a1614388d68b3b0e047f78063201e401c09c8e1f096a3eec78a827b0b3a3e344d8931d1f4a1a1c332d01b0c5f0c648c2459d80c6403c80381391c3e09ec1c08fef096a3eec78a898b1f4a1a346ee87bd11764b9c92c901f202a12fe3bb902287033c5480381391c3e018c80784b500ba0e047e6827b095f47e4867438180c6403c3458f15200e04e470f81bd096a00b47dd8d8b07023e34028867f203e196c2b188af264e09cc7a68fa500ee0a021c0c1bd1a7904e680381391f1a12fc7f78063201e1a2c1c0865f1f763c5425784d51f9a167442f88bb0d6609b47d292df20361bd43788ffd29f240522cec063201e1a2c0228fbb0d923d3499f932309a604dc7fe87c31dcd135613b931c895f099c14f84ae897f401c09c8f8d07023eec031900f1e2a12fc1338289053e3e9498f8fcc897f401c09c8f8d1e2a018c8078fbb008a0e0426084bf09aa3f3413b8365188e1dc4398859c89ab01bc059813d1d5a04dc77380bd016a197c01c8213267e3d340a6805f09aa09b47d292df2a3a232497d8fb489ab274c3cf917911724e4c7d244bf80de050c28d80b32036099c14f8687095f4c747e6438180c6403c24e84af1fde3ff4a7c851b202a0c16378901a8273401c7dd8063201e04e424e84af1fde26147fe4139a00e04e47f784c1234904e67dd8d45202a018c807813905431bdc7fe413980c6403c34586811f760a549668ead008a3c54269814302723ddc0598ee71f4a01ac10a92bd1e9907768fa8fa480fb12cc28e8ffc80c73eec1c086731e2a018c26a807d03ba387c69892d683bb3c541c0806300fa3ff477382a103ba0c1496c84d50ce61afa1e2d34d20350c1634e87691f9a09bca5b8fa483bb018c26a8f1507023b9c03e8ffd05421d8c016807f0ce60c147f78769248a36543ae8fcd03ba407c6aa8950860b08b434286be854304a4016805704ce0a8414b828b1f9a3e347d289e306ca02343dc839923423d3411992450c5e3fbc116c49b133d01f626a8ee726ea1da47568fcd006601f470f89e3060a099c14b828b1f1a0d941164305a6ea3ab43398dd91e6e22b434f901b1fde3e94137830480fb19cc8f0406387023b9c3398f15200e01f470f8d31008a136415188991fde406c21e80630d22051c9ba8d2902863ab47d280b3006602f410a806b1e9a15cc0a69318828f34c433984d925ad01f680383811dce3c5403f8057005a06f403e83c504ce0a8414b828b1f9a079c7c68365045a3ff469f84b1011e025c3dc8fef234212fc1198a810cca287c0a3422d9f4a3b9c02b93751d5a442c3dc87b723421fe4116823304620b1c317901504aa536c48f43c59dce19cc1e2937509a23cdc4568ead20363fbc24f934e878b3b9c03f8ffd1a7e12c404b88ad1fdd025e02b808f0f6e475c8fa934d1f4a499480d407d9e2a401c0de802d07023b9c02b807f001601f47a6807900ee3fbc7d2849f0d2e0f145318d3f012d298e339937509a23cdc756934f20350f1624f802d00ae099c1508297254a267c7e68f8d0f723ff48d093751a26376c75682d1202901f678a9007037a00b41c0807f02fe077c03e82a105163f341cc8fa480fb01fc80383c51f1a26947d2807d04d61a7425f8b2b1bb212c47fe49a59dce015c03f869f00f637647f785731a7e127c94743c580fe) (q (ReplayFast.packedGroup 6 0x3ab202ec02b1e9a012c7fe805d012f051c7e6405d800e3f7c253803104aa02d2015c04b1ffa1a7c10e814f051e01dc1308fcd0a4a0bfc04b8f8d00ba3fbc9229007038200ac0038fdf094e00c402b8129209a024c75687b7008e1f1494a802680bb01dc2928f8d051e3f3434f8261012e053c0038fdf00963ff4253803100fe0874235805d209a26cc7568ee71a7e011c09c809109ca1ee40e78d348097012c34f80071fbe08c470f80310176123426d84c5200e3fbc2b9805d051e01dc1308fcd012e070404987b723ae3eec76692651dce0c4480d40bb8462387c02585710d3e001c7ef88c91fde125405d90070eba407c1268f4d0256001c7ef80311432095688382751c09093634f80bb200e1d7480f82311c3e001c7ef804b0ae223247f78495255a0a3c03b82610ec63f3429280971f1a0d9c6aa8c46817708c470f80071fbe012c2b888c91fde125434f92ad202a08742b9828f00ee09847e685250176025c0e08f8d1dce496c25e4231809615c43f884df25b6401c3bf8572845b001c7ef87690ebe401c6e1901e841b1d7c80f404b8096051e3b2902282733ff409480f7000e3f7c253807f156e05246d48319202a1bcc80d404b91623b9c025933d1c3e1a7c05d825e82573e34a858fba81773f3404b82550d3e001c7ef8031092a3eec18c950b20361afc7c683110ce22164745901e80974cf470f8fcd091a012c7f784c900f64d4c8038525012e3e340038fdf22e602d680f807d8eae408a025c69f04be22c47e6933d1c3e025c246807d0095025e6c582751f1a3eec026933b265e0c541bc915480fb4cf470f805d091a3f340038fdf09b6401c238885910c245ec3df8dc324da407c9c28f8c8097387c02e80071fbe00c469f928b012100ae4588ee6800f001c70f802b201e012c7d2869f052254f2025c04b0056403c0038e1f09b201f43bf8f4d1f7622940a390b503ae269a03ec02b201e001c031ce1f05463eea015c0071c3e01f4269802b016a3eec031932b1f49018e03e809710be22ec0318f8d0cbe12341369392816b018c7c680071c3e01f42698ffd1f760c7c4f08fa4812f025c0038e1f00fa134c7fe84d7200e12340158fef0d16012c36487c31e9a3b9c47f81371f75025e0318f8d000e387c03e84d31ffa00ac7f78097116e475c3e18ee7063e3e941448fba812f099c0318f8d0cbe01f4246802b24563fba031c04b027201f4246802b1fde1a2c0038e1f09ae401c0318f4d0d92217c45d84d31ffa226c37b8267202a29847dd40638d02001c70f807d091a00ac7f7868b0096013c6c5814f00d6072c8d680bb00c63e9414180af049609341c4812313760de41fb899126523b9c17f927c80c7001c70f807d0096053c0e587f7203e196c035848d00563fbc3d3826704e2018c7e6402b800e387c260807c800f04ac025802b201e19cc02780071a563fba003c02f009600ac807926b200e01fc24f800704ce09ac13a8fbb1f4a3f34766869f051e3b9c6ec8f4d1a7e06dc4d28096800f012c015900f24d6401c24f805d08d600bc0038f4d0ae606dc8404007800e3e94025802b201e49ac803849f005e01fc14780771f9a070405a901f26e613444588ee71a7e025c7dd4007809600ac8078673009e001c7fe84d108cd001e017804b0056403c93590071b8e1a5c7a6822d1dce01c400340b58cd200bc936836704ea4e22015c04b00fa123405a8fa504623fbc3458db5203e00ac267900726fe3e3413c8d3d113607040db88b71f9a3d348eb807729ba49c2015cffd025602d47d282311fde1a2c13c802f045a3b9c039802a816b02d43de88bb04e601f4246804b1b6a407c32d9392816b016c139807d091a01fc02580b51f1a1b6c10684cf0976401c7f78db50f3a407a106cffd063e34fa05ac20d016a012a106c07d091a3f344d8812ba6fe3e32015cfbb0096013c6c5802b04f609e47e682811f1900ae1188fef0d16087403e848d0096362c317901b0d4a0c6446b868504fe3f347c6802b005e401c2678ffd045a3b9c32c812302563ab4768820d04ca486232cc02f297518be1188fef0d16087403e848d0096013c6c5862f200e00ac7e6828705023e3432c8ead0cca3d340db86c923c62552332c21d0096013c0a78dbf04ba0bfc089885b1dcd1966317900700fa12340258db5203e226c69e88b71342475c1888ee68c5f01f426787308057012c0e08d3d1f1a1a0413f92cd19f23ab480a802b0cb108c603e84bb1ffa08c44ef44bd9da23ab2118c62f1f7504e66da901e816b018c1498fba80fb46cc02540638d0242da025c07d1fde04e405a8f4d0462012c7e68fbb00c6403c78a89330732387c7d2804525be352c257d01b02861cc209cc07d1fde012c7e6813900c6403c78a848d09ae387c13d805d095d02d60258fcd00c6403c11884bd13ba02d2118c063201e197c11840b580fa3fbc0258fcd0272018c8078f15097a3e3446a87f50f7a02d480f92511c3e128486740b580963f34031900f1e2a12f47c688d5234222e403e8fef016a04e47dd893325ce387c24c804523a216760a18ffc897b01f47f7804b1f9a04e47dd8063201e3c544998e1f052a4b0a03ec139097a01f4118d1a51f1901f609c84bd00963f347dd8063201e01f470f804504623d341cc83c59f4a0e0635582892a7908c68e8961702861a8c4ef8ffc80fb) (ReplayFast.packedGroup 6 0x1c7ef82fd24921672031c001201e00dc7d2805d1fde018c7c682890d1601b40ec8f15011e13547e6408f806e3e9496f828900ba076c96790b50a59019e01b8fa50002403c13380671f1a09dc7dd8fcd25be406c047900703b642d4398408f806e3e94000900f00ce3e3413b8fcd051a3c547dd92df203601747f7868b000e3f7c424884b23ae1b241888f4d1dce07448da4067806e3e947dd80639eee000480792df095d01767dd83c5006f00dc7c6805d202a01866a28fba80bb00dc7c680430002403c0038fdf0dee3eec7fe8295130a050c7f780b300ba45ec8238ead05ce574202ec06710b24a9a01bc001201e09b401b88b900b900de01b8fef00de3eec0038fdf007a0004807826d1b1645ec8d08895058e018c45b87f9011e40547b3848b00c23ff491f8ead007e04f407780f10166031ca4181f3137e1614803406184a2146c28e8ee700c202d2047c001201e09b40038fdf007a468444a917b0db233da031c001201e017600393051fbd012e0038fdf0002403c13693068077192c3704037800e3f7c000900f04da40ec000900f00ce4a9a015c1d321ed00060038fdf00023e940158e1f00ba018c01b8f8d1f7600ec78a804b03ae023c94b80b7216a01bc09e8ffd1fde3ab48fa925f1ba9023e0008fa5006e3e347dd802b1c3e00ec78a804b03ae018c02e80071fbe137c2668ffd1fde47d442c884d22f640546ea8ead027a48da025c03b1e2a00dc7c680630056387c0008fa5000e3f7c7e68269009613347f78399129a3d32025c0011f4a3f3401d8f1500ba00ac70f877f14b500ee0008fa5006e3e34031805d0056387c0038fdf00763f341348d01266e1fb480391d709c2012c06c403b80c600dc7c680071fbe1da48038e3710a223042b0875f203e0db43184037806e401c3b4803a80fb4bdc80d403b8056387c01b9007238a3d3403e8f15029a001c7ef803b00c63f340d890fb140501f60158e1f006e401c8e28f4d00023e9414d89a6806f00ac70f805d011e3fbc6d8821b00c600047d280071fbe168403e8f1505364e1404b901f0ae2166c333855f045e01ac0a788ff10b227548bd803680fb01f403180071fbe02ec7e6901f0cce22242b88128817700ac70f805d011e3fbc03180011f4a001c7ef8299017500de01b8eac825300ac70f80011f4a01740478fef00c6001c7ef80971e2a01f405dd0cd203d025e7e680011f4a00ac70f805d011e3fbc34b8063000e3f7c9c2901f0abe06e46938f4c811f19d434e94ee80c701740038fdf091a293c80384911fde1a7403193991f19018e02e802b1c3e001c7ef8a4f200e12447f784a31ffa34dc756848d0d3a4ab480a850505a23eec0a18531262219c4020901f1fba3c541b6828480bb00ac031404b800e3f7c01e80011f4a09a40158e1f00de49140ec875d1e9a3c5480f81b1029a1594986402b812e00047d2805b000e3f7c018826f009600ac3fe87bd10be49d40499007036a3d3492280d8805700047d2826f00b6001c7ef80310056212c42a87bf24ea024c80381b51e9a491452a402b80023e9452d80011f4a016c13780071fbe023c0158fef016a01747c69245200e370c80f80bb1e2a25fc33190151f760ba494640bba70a0a5c7dd408f80563fbc02e8f8d00023e940038fdf0a3a3ff41cc8fbb1e9a0a5c31a92451d5a401c280904708ae405467c8f14805701747c6821b00023e94137805b000e3f7c01883991b963d3417f808f10c21efc93a802b012602448038f15035a048c026814f017627f4a9040bb80ba3e340008fa504de016c03f8d3f016a136c34c8fba811f00040ee405d80023e94137805b000e3f7c018866b00960c9c78a805d0f721edc8bd91a123ae346c1199369058e0d741b1808f1ffa02ec28e80d9a3ea3fba05dd01f0ce20b1c0038fdf1ba234b48eb87f900023e9433582150876362405a8095202a0b2c369851b1fde1a5c11788ab0aa620e438340b59f4a406c48f935e811f001c7ef80011f4a3eec02d8031121226dc7569015008e4a344d5901b23d23b9a02ec0011f4a001c7ef804b04de00c493a9107200e3d349228fef00023e949998a04809700047d280071fbe12542558fef200e491452d400180020a2c7dd402b892a433a000c69f000e3f7c0158f15267a387c0008f8d1f763b34773805700963f341938275091a125425586bf1fde401c33895c100f6407c82e8950809700047c6804b267a387c0158f15051e08b43b4875f1e9a2144803901f029a1f640b140019f76000499e8e1f1d9a18d477381251d590006000804b267a387c0038fdf00563c5401d869f1f763b34773805700ba1ee43dd917b2342463c1168fcd011e3e34a85848d09b613148038fef0ac21aec9a68f4d2a82406a047c2751a0101760038fdf011e023424684ab2a16401c7c6876904ea3f32000c0011f7501662e581e6800300ac78a80071fbe4cf470f8ffd094e017402c8fcd00023e34025803b1d9a18d47738ead00ae02f4280808f0f721f0406c405d916234fa02cd33d1c3e0a3c7a68059000e3f7c253804b00563c5401d808f0f7245ec6e0820c80974cf470f802b1e2a06ec0d78fcd051e3d32015c69f005654f470f402b80963ff40038fdf00fe00c4253802b1e9a016402e8f8d053614949c28fcd00e6407c0da8d3f0cce023c3dc917b08b213fc28090151a32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x193c32486ef003e00440798ea92026264c2f985031d76259a05dc08f0242193c324821d043e088410d81a9066a0cfcb028411138e0bec09986ef1391023e090864f0c821b840d4833f0176256a011c1210c9e190401186e127fa0cfc0954023824204f409b8143043e086c01183eb25f2237417d8d211a2e3d5c4f440238242087c1108139024204f432786490022008c8bb808f22ca47cc095829f014e04a40ba8a10825701f44ad4129824204f48bb81430022008c15180a70251023e090813d22ee050c03e864f0c92103404780bd06720a8c05386ef0022008c094c1731eb102f64eb86d91385023e090807d027a04dc0a181230c9e192410e8ea71f3e3b8c05e869306161bbc042c33912b501f600c808f025201f410e821b0256177c1f58d49010a1e1c3ab8d7e8257048403e8129011e051c11086490c82194c1338347025627b409e83f9043e087409b832f0dc645dcad489748257048409b8267028e050c32786490c82087410d83e523e64b4c370878712021d5c09541478242087c110813983525812047c07d0252023c2168765075e068c090821b043a050c9d2813d0c9e190409c8427107a44cc0a3877b0dc202140d49164828f260454286f50f1d04e651b853d144904a64e5807c811f04843ad88f280fb048410e821b027201f409e82eb05de036406d875f0f0101f609c807d05da099c3248641043a086c09486bf011e388a06dce3520f2410c1358e64811f036c090407d827201f410d821f05f61024047812104ce087410d814702c63e3a0a3c6490c82004401186bf0152051a09cc2670242193c32486410022008c09c813d02521afc05486e122ee35540a3c175128a3c5a094c129028d058e808826d1f4d051e10d8f8e8273086c10e8e22825304a4478412b8e3a17aa094c26d2021036673a952b206209cc82b40bb83d6103c8b240b58b4646ea059c5c5238d025e0bf95968123161c2f6408f843a086c4e58e2280fb087c10d840f05f501ce20c960480cf08ec4464063890640d202ece0b0eca3ef202dc257241101468bc90a880970ccc15d8300807b1e4c976403780be02f43d14007807a3f3401b80071fbe000480784931fde12a480384ad1c3e012c0e98f4d07323e941c08fba809700f47e68037091a001c7ef8001201e12947fe84931fde12b470f806f0952401c7dd838102863e94058800f07323d342c581a6807b000480780071fbe00dc2568e1f094a3ff42549007091a076c4398fba806f001c7ef8001201e197402e803d1c3e00c40318ffd00a23f3401b87b90f7a45ec8d088cd1176421491f90151d5a408c3bb901f26d24b9c7c686330e3e0d6c69d40378002001c01e803700c6139c7fe8e1f201e016c02589de80b7000401b8007007a018c27384ed1c3e01447e68fdf201e249c7a6858b006201747fe91091dce024c82481ad03763ab46bc89ac80a3000401b8007007a018c2738ffd1f763f7c70f803100ba403c02d8051117222ec8bd87bd19ee150404840518002001c7dd80511fbe0174974900e80c700f470f805d000e3f7c000900f0cba019c3db87bd23ae22ec239806280cf00f470f805d006e000480780071fbe019c261851d08f211f48038ee700ae494c8208f15035a06dc0418f4c80cf001c7ef803d1c3e01740008067201d01b6a5c960a80c31b042e8404b80ae28a201ecfbb0002403c01e90150542017401b8001201e001c0308fde807b35147c6806d20364b7c7d2804b0002403c34680071fbe00f402e8037097e407c87a900709960362036c001201e001c7ef805d006e1bd47fe806189ba050c263900713b63fba02ec0370002403c003805d202a01b480d80611c3e1bd47dd8ffd09ba0c5a030c0611f4a099c000900f1b1609ec13c8fbb1f9a023c7c640618002403c139826d1c3e01847c6406d8002403c7dd806d1f4a09cc1368e1f1a8a3e32036cfbb04ce00048078d8b00da023c96f8f8d04f2387a02ecfbb006e001c000900f00ba3e941398e1f062e1374150405d8002403c02e8f8d04f2387c96f830480bb099c000900f00ba235c182406d8002403c7e689ef13ed01761338001201e001c7ef8d8b001601cc036807b1dce387c7f7827b1f9a01741738ead1a1601f4823405d85ca091c12583750c720c3c12f4037806e387c02e8d8b04ce00048078fbb04f63f341398fa504f23e3404790150de2342c80d408f8cf60ba46d0824900160dfc9aa405d800e3f7c000900f0cba017404b8fef011e1acc3488fba811f025c7f780071fbe00dc70f80310002403c45d87bd0166023c7fe40b3806e387c45b87f9012e3fbc02e8fbb00b6147428d92b10169025e0038fdf006e387c0009341201d017601b8e1f0002403c0038fdf00ba025c033d3411fdd01760338ffd000e3f7c01b8e1f00620004807865d0f721edc3de917b0ff222ec8e693930d6640547d2868720363eec362805d2b11025e0338ffd000e3f7c01b8e1f00620004807808fa2123b9c29389de80cf3f340038fdf006e387c000900f00ce22dc45d90d50ff23fbc3de89271e9a146c28e8ee700ae410405a81c113f62322033c0071fbe0004807865d2456018e3598fef0002403c3438a0880b7016c9588fa480bb000480782ff063234e47d240518002014480740379f76019c02e8fef006e3e9414495cd1d5a018c8038001201e) (ReplayFast.packedGroup 6 0xa6c20b82ed12b10a6e3ca82c5131e10f414d81e91b9a375c4ac85890b16174214dc0bb053626521c4c5f113110e16a41917701ba0e06a5882fc85cb02ec19382e514d10dfe081896c86f3058c8ed43278be20c9a081c1070206009a1bac41902260822188c43b088210fc2f8831086c717c42b4887b12850b1639e82c4868f110421f82ed83d24bfa162c441087a0bb20a8c441087e183c760889d07be21aa064d365082e10140f59441058a4874064834907ee054408943278be6294218fc5750a1d0c6620985fb1a12378c0278db508d219e44ce42eb8ec21d9c3c142e58bea297214dc441087e4bfa0fbc56902b6378a0c2c43b088210fc0fb40bb830a0c9c18c80bb05ca0a6c21d8441087e4f4c36791ab05d6169451e8d7526dd0bae05d8f7b0e2e4f4c36782e50876110421e843f0ace21e443f888305d621d42bf81e90a0e05fc73889ae830b0c9c18f80bb05ca17bc2fa85ff0c4e260c0eb89af030a17244a0432785ca48544c783270bea295a193d2150176075c4dc81e92756033c18c843b088210fc43688750a12295a18fc79901750c6605d87990a6a425a05dc2e5242a02ec14d8441087a288451985a50e7a0bb62be87b129090bae220843f10d50a3e2fc9238830b485414d818522521f943d8828f0b420a7418c42e585d64fcc17242eb85ca485414d8a651486251c18f82ed1b2e26d2172c0bb145507de2fa85090aea15a2097c5fd119d02ee09782eb0b920e5c2e4829b0a9e50e42ee82e503ee190c05d42eb85d604ba187c73d131d0bae18782eb13050c664c785ad12f90c3e17589410bf24fac2fc854f0c4a0bac1878a5705da26ba187c5f90a9e0b44900430585320a862bb878c825f0c9c1a3830f064e0bac4a085a1025e0a6c15089a905da16ec52342a1868e168409783270a8e0c64431913705d626bc2dd82a0825f0d1c2ff832705d60a6c51e89410a8e022418785a106320c1443480cf0faa260c09785f901ee3a5a187c2eb12820a6c51e830f0b662942187c2eb12820a6c1878a3c868f0bac4864327864e0bac4c185c923850b9617582e5135d0c9e2e482eb0bfe26bc46782e4863f0c7c2d985ad14c90c7e4a385a51295000e207912b01c207e40748002861f048c21d843d011238547ea830f1fc90c6621d843d011212e2168c5f90c0217248bb948329621e4c74993a302f20b4496e851704d90c5e0bf91da862b118c230800b2c210c464478568860b022421d843d026212e443287d085d70c142fa94110b921684175894705da16ec5324305887610fc22082eb03d221ac43783050a0e1b3c41e85f7084a0fe4a45430585d607a421f844110d620f414d8539060a569c4f3940912f90c3e022806f01610c2e38b899c85db0a3c21a8d6685d717dc17582ed0f263a4c117896f1312248c0bb95f285db0bac40984190bee180420e829b05da0c2c4bd94b1290645dc20981ed087610f41a595d12972367c0a3808309f217b42c78d0921450c2ea58948322ee104c0f6843b087a059417e8d09028e005406e84f903320d2c2f68a5f21450bb621d82ec860b14e42a0890685fb05940b942eda2ee104c2fb87932332342485342eb8bfe256420985f9053610ec21f81f902b61e4c9e2962d0c4e26d48fb89b90e2e17242fa8dc521b624a2172c98303d20a6c21d8441087e17dc4be89890a7217d4435886f0a0e1b3c36c89610822522a168c6010bf218a2165c7930c510a864a08d6714ad0a6e2fb80b2853307a4220843f0bae1fac894429788f249a4ab4429188f246da147c441087a06142bf41c9810e0f040e4428d82260842144d0d91d1e09bc8444285887e110441a42839f8a0e747a2428182ca074a13fc65b126509de02395f702e909b60f5864d0bd909862f98d7684ab104c886424d879205da125c4771991091e2a8813b2ad508ee11d8e5d04d640f211dc26904de38b20fdc40f03f508ce1f6916684634ff47b39440845f1724725422daa6e2672110cf03043f2edc585815f1799087636295d884370db43d5421586da1c94119420d8cee1b1c05e401180223b420fbc01122b1027e008809e82fb00440be41dd8022391a0edc0111d71000e008800283af004487441d38022110a0e0c011070906e60088a488353004451f41a3802228ea0b9c0111469058e0088a2c828f004451141398022287209bc011142d04ae00883e6825300444ff4121802227f2089c011022503ce00889ea817f00444ea40bd80221952013c011004d02ee30088d9021e49342954011802202ea011c1f503ee0f942ec85d08023004405e88fd004502f60088fbc81770044413802281571fbc691408f8be601f61fd91bc8047008c008869a804700444ad80ab23f9007e1009139224900661e78e788023008c00c807d011e17940908011067e256a008cd8f22ca02fc2f2821b1f1e193c32486410022194c00f86e101e6405c3c28eaf0bde17dc4ba82d10de6516c48b91bc811f008c2f2821b1f1e0064090864f0c82004400f84110dc203cc80b8eaf05a227a404785031326153c7ff40238032008a047c5f312ea245c042c53d2379008e03e80bb011e008c10e8085133a04a44e68347138602f48c389992b4e20f489b913322521e341d28f9e8253087410d875b2a95021603e8121010a01f404780bb0f26409c0948a2513d21e3c89695a68253)) (q (ReplayFast.packedGroup 6 0x8ba220d133295910fe05c8f7b0ec2503a008d483002245da21ec0e105f910ee12983b720b110d61e794e4868f1e4c168c2d10b510c161828aaf068e2bf40ea8aeb1536204c20c8ad72a4e507c1fd88eb15c2211ca489125150d07563008417080e1e5c6cb81d528d10f7e0aa83de868f0c14557834715ed0f7e03b81a6868f369c44e9133283e461c56b4305868e2b5c1ef941f11d223ac440884715362bdc6d38afd086a2bac1828424886b1e5c94f43df868e2b5c56486e92a022a6c2fd881503062b848a98a8686c707a489b9133074620ba1a3c34715360d8c575843507be1e4c57e43df868e0d8c5758ae107f61094422888107bd10d694f94411b6619dc2fd8ae107f6109441e91330f1e1b8c89b820301ee211444081eb07be2bf42ff86e11ece192c10e84f707cf14bc2f6854b0916005c2ac43df9b4e2bda1b1ca9b068e1e541b14389a45e3de21b1c40515c20f7c5648389066e0d8a1efc4150666460a1c4c41523050d8e55e93b321750d1e1a38a9b13e62bac57b8da7113a22a46cd961e868f3a4c57e430f866606361e491fa818307a41fd83532b6a108c8f286e5107a063489b882f0182080a182c3fb1d262b82060c0c101fe1f2c15c42e5882211848d5867d0f010b163a0876e85331d0439f80bc850b1e541584151820644f205dc6df0f0d01ee05d807b02a20a1453882c513820b94182428585ca01ec05d82c5138207a4220843f106e0a1447487e30f1e1e343718735040603dc14c8603017601ec4ca81510b4216642cd94a30aae121424f8cb4840b180c24190350b3608142f042c5817601ec4ca9177017601ec1628a39017601ec534899502a20f146a9830e858b02ec03d82c512a602ec03d8a6902a2169c53885b3149611dc4ca42c5817601ec4ca82c503e6454c50d83530762059402380bb028e05fc0cc93fb14e10c3e53885a712a5084630280f304210b1605d807b2906265203dc07b071201ec162898f061e1524193c5c70c210b1603d832712b20c3c2a482c529fe3aec4b44327861e152421d430f80f623d4220843d064e263c1a38959230e0c3c4b491db0dd205fc2c1434780f605441938305131d0c9e03d82c5088210fc321895903d220d444f8da713050b1603d892302a216c44c4429982fe0a6203dc15100f60c9c17283630b620d1c1628435078a26d40c18298858b048c16283de86c70d1c4a385f106c624a41e284350a920f7e224861107be12ba1b1c1ff09790d1e1a385b108850d1e4a385ab14c90c9e0a8807b07ce0c9c2f88549068e0d8c21dc1e9050a42521a3c3270b4617c4a488d53142a29641a3432794ca0c9c528830508e60d8c067888487cf0b9403d847707ce048c21d8d75050a227c25dce690c2112e629a94a3252111de23c84b880f7054403d84bb08ed12f62d08947125217c42d785a303d224f44a5828511c61f8c44f878d0406184439a80f70a6a116a25dc43b088210fc8bb93fd019e0c9c18c84bb128224ac4a385af127a1b6429e93710a9a36da25dc43b087a16d42d885ab1486299423c8fd088ef244c2d888ee886b28ac2d8893880f705442d0807b290645dc25d8435068e0a043ca83d50132508c23b44bb80f6104c2fd815122ee454c25d8913120616bcb1291c9110e1e541ea89071a7610541778477148a46148f344bb8bf6454c8bb948302a2168421d843d27fa0a0418c8099033607941eb83d5139e4ebc5158a0b13ca16bc1128a210902411203dc151097201ec25d89130b5e11e448344bba2ee520c242828080f717ec2d0843b086a4ff48a9948322ee0a04193831900de01e403d81e5075e0f5c9d78d751c1e3e547be828504d620fc6ce89c4897310ec21e83191fa112be142889e88ef510421d843d22ee377c7e843e788ee47dc1f38de2893f074c8bb44918ce219bc4ce4473887610fc2f9853f0a1229ac30844438b46252a182c441087e07a49e38304886b24642d1891286c726e42d189b4868f28cc2d18a2a807f030c0ef9511007e009a188c16d209e51740e9819b0132077a14bc78d0f1e1cd43718296858b1524489429b8566450a0c2c40f27f105461628151030a10d414d41518886061414d8151078a0c4449489b513e6268c0af836286230d1c0f4894113e62944507815f06210d1e2f9834688af040c10541518886061414d845702a211ca23bc04f26e6505c4ce415182b610ec220843f02a211dc2f9860b113a227c43588710a0e1b3ca20899d1b6a1d646dd415182b6054423bc36314a105462f9853f068e0544477831f125105461dc815088e7115c0c2815b06c628aa22bd4830535110e14d8185088655641b1444385360b140c28443086a28ac22b83c51369115e0c282e5068d110e0c2829b2906056c0b6836314260b941d8815086c710ec2208362886b10ec220948302b60d8c5324185830a0a6a18fc6050731061605d831f123a29a4a41917702b6033c52e854103090c7e05d8a690bf610ec220843f1b7a27c4a41917702b6033c52e82e50ad21b6418f442da8821d644ce43e79bbe26721e2c605100a105c8bb9483002217421ccc5fb021e082c74b94b101ba03ca1cbd57302410bb62ab819d02d2236a14dc0bb132a0e24176829b12ed0bb605d8995068e2564162898f088210fc6af92ff02a20bb41dc892285db06641ce8d56853702ec4ca8441087e) (ReplayFast.packedGroup 6 0xf9c38083310d622cc2264c5f70f26131c74984c9199a33c420f8cea89933a4c3c982d10bee131c27683190a8213241fd83bf23ca22f420f84d689933344663844d0b66132487744ed982230b4611841f87f60efc0af841f0fbe4892270c4e117aa0c14018837109c21e4c2a085f71d261304276842508222ec442187850dd22312276c34b0a95138601885f708261e4c3c291772b923ef21bac6c70a5d0dc6018837106ea306a1f3c7930bfe17dc0f5962d28821cb43948f670dc2083409c83e70439136675782ef1f790dd63c985ff0bee0dd4a398b5e86eb1e4c67185f71d2632fc0af8e510b4216cc9088cd886e32f1c1a3803083c717cc2d7844d0c1a034e535850a81a303c42928eae806300c45ee803119ce0c1407a8cd307f629b40688425107a44dc8998375230e30c4101878f01f203ec37280d3192233d41fd8425107a44cc3c69137225220fc40e81e30e3608a41b840d38062339c18280f519a60fec212883d226603441ba918718621e343c786e50dce44dc894820301f603e417f88430f6620fc4388a6d058e33cc287836303121ce415c87a5099e136406991810daa142a262c0e9004d0dd61828cb72a7630c421e8c910b6e33ca089d187194500c6018830506ea044a145c28b0ee10dd61ba84c489830fec5de43758a9215d4308889d1152211c2138d9b0acd044e5e38031860a03441ba8113006213042a484bd1aba184444e88a9226e211c894839d084d130618280d106ea044c018918717f21624614403198fe00c466f41e3a2661e3c34787390312078c26c816109c10e8e36b822905ad078e1ff91330f1e1a3c89b87391b360e8c0c4836f044e08a429d4031945e15240d685f301aa1b646d3889d113e228c89b916d10e221ec3e987b3230e0b5c286850b025a04c43808c1b0ba613cc8c084ad006203ec13c8d5d2252257c4ab84ed1a1e05342b5411386ea0c142a480d103c611cc08984bd8be217cc6784113860a0184224861107f6227445488470226109a0f1c0d106ea018418285491836337c2f98da72362357444e889f11461b8c37286e7226e21c43e987b32252080c02f80f9060a337c94f8735022e08b40f1816b02ca009c25e899d05861ca439680bd090e096c35644bd80c2306c8bb80cf097a04c20f1c17f00c2306c6f180cf026201fc25e899d085a1d6c0f144bd819e28bc367850b230200c439c81890a7508b63578757045911ce2fd816d0e5e0f3cb1193e71bc50dd618284730a920dd425e83fd0b12549c6574473860a1524068843d09820dd42f98472898330a4a9d8cae88e7184444e88a9108e109c6cd8472887b520c0b5843d22ed069e1ac94b91bc503462608305034e32442878ce7060a2dd407a8cd307fe034449f8c3081a303d466983ff077e109c42187b30fa620fc438916d03fe33cc06a86d90a164a04265812d026250f406882d70dfa1c0433580810203040437387cd0d6515f62d883b90ca1130618281a70afa130225ec4bd0be232322bec59d0afa0ff42c484490be233c22bec57d1911167659e8b6d0b13369c28ac8a9108e569a260c51509820c1228ac305230e0dd21a8c15f03890b6606a86d905b1069e28a81a706a22c4400f8b868a2b461c28a45758be62f5228ac515034e2f7228ac1a7060a13165ea85f30a110d465e381a7860a15d41a88b7519ce03d4669850f077e109c42187d3034e45dc0678131010e318c19881a5296a3cea0d3c35119ce0c1407a85750a1e069c5ba43518aea0c142a4835122ee033c260847d098a2db44e88b54898b13146668c2907f60efc28891e50ca2210c0db9330898b17cc6d38449113a228c45483fb226e1f4c4238c11225204c40da842688fb45dc07094830bf60b1c1ad872f2c46068cab282f1063201547d78f791f56154437f848d08fa1fb49168fac89832d7c66f8c1b04c212be257889c86a30d4420c8549057613045b685f3237a46c41fd86e3023e35042c48b54898317ec0f584c10a92069e0f582bb083258142fd8607023e35040aa81a7249e1c341ac8077133a1c4c192832f0bda0cc4177851507b2131475f44c188320aec208962326c61b7c36e80bd08320aec08f8d410272559c260435183d60aec20c960506a2152466f85f30c2222744128b5f0576167465f841923620ed4371811f1a8256dc197459d88320aec8d886e3023e35042c4c32f00ee13022c1c6df0dba02f22bfd1512c4515d6182857519ce32dc07a95ef19a515d618285490aea2d2c25f8b6c8aeb0c141ba8575195e15f689291b904c115d618283752a46449225fc5f31d750dd625f85f319bd044e6cd8c1080c3106415d840f0ac201841ba811302c6178c89e406183260594030457388060cf48b4456d8e2e15b22b3d187170d158620795dc8a970c1407885251d7914ee26784dc88ef11dc5c3453184f65712292cbd501aa2e8a287c5492a3514265ee89871761140e36c943c89af007c616407b8e46230426b40038bf2000a01bc07b006d13fe03d890489db01ec3d0400980f60022270c07b0f59137603d889289b701ec42944d980f618da26bc07b1121133e03d87a8899b01ec3cf44cb811214ea264cfe10c423f52263c5c5242113161e183bf1891130e27c958089830eb40d344bf930e328a25ecebb18d112be89b820088ef15246b24473930e3012221c5f70f26))) (q (q (ReplayFast.packedGroup 6 0x46bc37480c10a7a0724552856787f60ec476040c195be030455541fb8022196494e8d5f0e6a183c4548847038a180c44f88710bf6103c0f582f10a7a19040fc81fb2c1617b4067814f09de143431794a289131b8c0f580750dd20df415d8d41023e10640ce819f23220cbcb02839786b21914131437d959a144453e42f19506144456f40c1876203020e2c65900224a7430788a10fba357c39a889d063217ec207835b05c6588c39784730e56160c1be81f903f655940ad816903820bc424486490b3617340bf8a77077207121bec40f0c0a159c070837d072e07f232cc01115ce17cc3048ae9063219645538da70a7a357444e91b10e6a44dc3718203225203dc0bf90eb196a11e4289842b15c91966008865915b62ba457385f31b4e14f44508ebb0fba2b3c0308a7f266a057c1da95df038919660088ae70be61964553847314fe4cd4b17465980222ba457385f30bf61814a488a7f1dd6227489996230e56160ca0f8acf0ace047c08b8483033e068c32c469d913a22a46cd91448d372bd42d78aee8d332aa42d78aac8d2f03dc14846938c8248f2348c5db26851a3623484e88d1753ec33a4685a65e456c27445318a620a22309d1350c251a063a2874f072119fe73f892114e6438232cc40f01c207f42ee86050cb214ac371847c8cab067c07989bb01990e5e0b8839681c3038432a4397833e06741cb45238242155c291881e8c77176c2ab863a8cf320b402084e88ceb1ad435c80bc8ce7120c3a0859a8cd71cfc3a28636851b106414646658c26529409846638e7e160a32cc605081e14ccab584f903fa195607480f28a8b151481f46538bba0332327d26909d2564a2b3c74109064aec2b3464d81d201046f146378b0626722b3c6090e82120c2cd85a10b7e46bc2a892228797178440f409d87960cc411b809d291d13162e1847923e112ee0cd856688fb14d48d841c98c0618248d888210c22227437180f71b56179c65a41c181c21312061c1c91139004631b847d0186103c30485fb22ee0c6407084bb06b61cac39782e32c460704ab286df0dba0bc405e8741091219242cd926902fe0044a8086e31969192630485bf05d61d8c734855112763fd47e98f8124ae3f8a25dc4bb0be217cc00f8b6a8977520cb05814f09ae19048bb8609097616842df842d250e52842a882ef129d12ee301881f1b5611e444e84ba8c83103c2ed855703f607e407481788c6f11f4061917701c217ec9ec8481113a44dc899820322521e343c780f702fe1cd437186370e56588c0e086df0dba111c68a4637a7b2120444e9137040603dc8bb94830c12582c26b85570bfa16fc21692870aa20bbc71345fda7b21204af3889c8ad701bcaff454b8aa210aa23ec5610c12520c8bb856b0632059407080270a9617f494f426d890a55ea0e4c4791b56179c88040c383921524061826d0c1215c42f291bd0c220fec4548847224a11f458c41c9818609b460b853f0c1215c430181c908fa30220e4d177019e520c0ad85fb163630642d88c170a7e17cc75d8bff1aee22843ee889f10e207ac1ad81c92c162f942ab83310bda13bc28686cf085a3ec2317c6cf085918967ff9609201109b62a4860503d617ec8bb94b101c203cc10581210aae09b429185170b2e167c3a68ffe80d302c48e8806904151386a33913c890309843078cdd0b622d6a061c0c30bca13842a485610c12120475d844907f62ff408b94830ad64a7c0b285fd9f5e15b42a845e58be217cc61345e38e9236ca2dbc5c12a1116b61e387270e5e3e5c44382e92b050e9e12983a68b534c3c86e45a5ab1e13a2276c4850b35120660c85610b86520c8bb831902ca0384013859d2a12143c04f848109d9167660b8609182a1544284456d804e170ca84874f0a1d15ae2b0917701c2520c0b280270336170c8cc95650eb61d140f2806f0b35159e0ca80268a9714d473485c1013e120427244e1aae61382292c47909d1143e2e08027013e5222284c5af2aed13b63a984e889c305b4827945d01c2009c0cd84778b86420a20fc121033e0e5e07989bb09850df617683968187158417e40758b861584a5481992af6230c91d80750bb6009c06181fa85fb529c1f694a9033204540b982fd28f9012e182803101fa15d4025860908ee1422025c031082e107c182860901fa15d4018804b0a1103f601880fd239210541b88887233236cc39483d50bf651ac8ba95d11ece1d0c8cb86c286e31e54018403b86fa4e744ce863d007503f601889f32c1617ec8ba94b906e200c42038795034a17ec8ba962513e634eca4184d72c1636cc18293c105de552405c83d30ebe1d24ab8825d1c4a2fa462180fd1d9d135e00b800b02f1130679c81c8883f0cf485643718bf600c420b92e3296204aa168d4931a762672064d4b10bf64b8c3ca89f30192582c0a792e08257181c9b0812a80630c14018837109c20b445ea830500620dc427082d10bee1e4c263841f1d2613042128b11107a20fc421844310e21ecc5c384d7007a1e14161872d0e520f941f48411017a57948cd8259069d135e5e78bd9089a150436791ab0e02142c85386b10a4a0cc45c9441f9d262ef45e7841f17b113262b6899c87cf1b6428542d18bfe17dc3c98e9305a2510418c86cf098e51cc2648b6d16462d545b38b710a820fec22684252276429c42180f70f66) (ReplayFast.packedGroup 6 0x1ae4131877320223e9c0e88d391c41032e2a48157024a055c23c86032a32004483a8005032a0d6406582f10576104418987450e82160c1618787053217742ef96050d5614cc094831b048a0bd2189c4110576065423c86032a3248f42ed85e90052581405d813908ca04a418d80a30b4902ee208872d01750bc6002819902ae11e43019519032a0d640cd841b08220bc43a287410b061e1c2ee85df29f6581437791c10a650bc620884790c06546491e81c90bb617a41a680292c0a470415e809f09d23424aeb427f9f5a11bc7d941c9815a131435e83d703ce36d43b840cb88f212342b88d7b1fc6032c15d960503921d143a58ffb28f6138c7fa80ad26fe196c23792d52749072623c845b24d20c8cab440cb9af606640cd84790c06032c20d922108225814a7d91c10532116a0abc6090aa239a47ff86090aa239a46bd8ff3039219cc3048011000a39a42a88d7b1fe6055c0e484110c0609fc18986910b3215542c1878705860bc2189c4110e9e1cfc0f281e10b0651d41618067053109fe208841b04fe176c2aa855706b2160ca7d878705e31cb405e41c98c12154473480050c0600440ca819905e20aec0e485e70aaa163c8a7852906b20c8cb0241c9a0ea07242d78611113a36ac5c242f1800a06640ca86090aa239a43018011083609fc2aa858f229e0d64a9f960484ff41d40e485af0c2222746d58ebb18050726308889d1b562e020abce69002241d435d8411000a0664734801120ea528c2cd86912476120c2aa85830f0e1cb407680bc800b0014008868b02ee1a4c78b85bf1e164cd4b10827f052e14d40e4815720c509fe47488eb1102211c6d382f0800b1a4c2df8004815f45ec8d08dc10df63f849bf8f8e8053104435a87570051001634984790c060044a8c817720ea001478b94d90a9202bc3a082990b0613dc076c2bf0d561b32057c4791fe240242468571000e48f434a85db23b2077442c86b522f61dcc80883d91092099c7f0846f26fe197c7c7400588221a4c23c86030022546424681770ae204940028f070a92055c921827f034200742ab80ed206a16542c187450e963c3c7898f0d0cc211bc13380af0d0a4a4a13fcde700e201ac33541578d2611e400881771e0e04943019519091a461c0ce819f06b209fc3a787450e961aa47818f131e1a055c77f427f9e1211e46a181250822180ca8c86b3040e1484a7d96051e2219d478686f11e1e0b847804125882211e4301951921c6166c2ed87450e8200a62c18786800b1a4c23c8603002254642468571000a3f9401481250342155c81a85950b061d3c3a2874b20063f1480290011bca198426a827f08de3e0c70a82672b0904966f3807100d63a8c76f81251c2900a634984791fca180ca8c848d230e06740cf835900521d3c3a2874b0d523f1480290011f36055e32d82710f4d00a60ce84791fca35f420886032a3212341638571000e1a548ec88592342055c07b8207024253ec33a90010052138c274853500fe184a014c02926fe01147c18e150cbe09e48e9415788f249a400890750c1232d437191ae800b104434984790c06182400895190a92197492180050e6a1d3c3a2874b29321d042c187870bba177c0ab81a1003a03b418985332a4254fc8b1831b2c090c4e00890750dc6184444e91330f1107ee9bf8469240e0bec189922082af379c03b806b03f613a48ad9292800b490c20884790c0654642468007247a055c0d080551bce01dc038806b0d46499c43087bf000a1ad435e8583265e4a4a002c6030ae2193c9bf8469068a195c23780048d471a8c76d465d8a92004483a865d0d771cd46ae465d8d2611e430180112a3206741ac918703da152420882c70cba1acc08a8207024253ec33a86bb29e213a4af580a500864ca4949847b0b051aee0148571091a001c34a91d910be22ec43087bf10b2468491e85db08f24dfc684845f008a02f4275852108f654b413380051136225492c8f8b0eee3e1a002ce171d4a06f400246b388f249a400886b28cbb1a4c23c92690c060044a8c819d06b2461c0f68411091a15c435980f72316081c09094fb0cea3f9c35d8fd109d21974052888907b23f0235dc4791fce001c7f5868f091a4dfc22f8f7f017a135423d9189227e3f02359d0750c1232d4355c6e323611a8e74f81251c211a4e00886930b4205dc3048e690aa21894784874d0ec61d643b3821f000e3fd47fd8fc30cb61c141b4871f11a61ebc46a839d07363e047a18f99234a3ddc2c5867e8d2700440bb86091cd215447f98f09043e16bc2da8b0e8d1733f454c466b9d9637a40928e988cb30edc1d88ab48c931544324464d8aa239a488846499cd23fca2cece690b3a306223ad14f0b3d107ea8c867906b21a2a1bec4931ede41fc23a94d704ce3c2402a81d91c2504de20f813683f70aac060d37f09d1004632c801101821684244837d03f6472c3249509038245da324c5a1253a18be34c8e69039107ee00880c109120c640fd85a10d26201a1bec48900ea0df2244c5fb0e8219ac0ee437d863207ec2d0929d100e0df441e884522662204857829686fb0bc429e91b11d761b8c244940306f907ee2d085fb2c461cbc239872b0dbe1b74403858305321ad423f877109d2166c1e681c58c9a4c8a060c011253a1964163860f1abe46bc4548735108e071424481fb0b86)) (q (ReplayFast.packedGroup 6 0x47457381a10b7e369c44e91330f1a1cd4301918708f22a9c9349100834304640928ae715d200143048ae5073e152a092c011023a41d408c8549230e184444e9137034216fc092817f22522dfa0d0c0110c12001483a81190c22227439781a1073e15441e785c31f86366c2ce411d8232004408e962102f72b3c4ec8ae6823b00143958119002215243979075023a0f3c2e194e304ee05ec15e91b10c221b8c44e91330f1a1cd43b880290cea17743bc86cc84ef18242a8839f00ca3fec7e9855f1d76328208ec0110c12001483a872f023215240d085bf023a120444e913722662dfc2fe878f0406179c121c6e324f504762a480050e5e068400885bf0e5e1cac2048125048609dc3a0874f0b0604741f982cf04824c0417d411d8e5e047213bc5bf024a11e4302872f0e56102491e85db2c4602ec01485830ee20f34a98834d0d5a148489e83ef2b1e13a4aa29322848716fc092819f08f2181424685711ff63f8c121874b0e9e1aa47fa8fc31f32196c138846e848716fc092819d08f248f422d85db024200a40e4c4e3008a13aa0d0c119000a0d6c2b886090aa20e7c66b8ffb1fa60194333874d0ece1d8c0038fc31fea1c14344837d0e3d0466002872b02320b8c309839d0626176c3a0923c82f7413c1e7850e82531a442c19622823b0e44ae991be823307248c38603000a0e74397872b02321b7436f8583053204e424186730b2a49a429980710aae04a40d083cf29c5046630480110392461c00282f1073a1cbc39596212c46177408e904f079e538c0948cb50272090c08c817b00c9090e0e48609000a588c2ee801105e20e748c3811d209e1cbc1e794e3025232d439581390e6a1d2c21a839f1c9905ee08c86911cd223b434c411dac46177430482bb02f632d408e949d06360eb40d081250a1105eeb1185df0c061cbc39582bb081204e4376824305f644bc6f38277063a0b7c8ca817b072507260e48005073b0d6c2b886090b7e0c4c2a88e69073e1d343ac87670ec63fec7e980071f863fd4382868908360df646588d1119a475c8d188b906fa3f8c1ce858b1e85106e333871e83a30664a5481b908ed0726002847b0e56074418985b903924b920e8c00508f60f3c00882f12c42106c39a87450e96538c0e88435800a0044178962108f204942d281cb086a11a429484e28837001423d801105e2588423e800508f60f3c395923d0bb61cbc20d447d879e074630485511cd201940e8869a88f711ec002847d0e5616e63a0861288fb0bc423d9009100e11f4002447b80220014178847b0a1216e43a587352c42102423c8125248646fc2d295a10d0116e600282f10e5611ec28486090c0611e4a5e923d0bb61cbc01480bb0ee20f34921952108d24c8c327447b800a1cac23d87410b72184e2c18d548b73001417880110a1211ec3a0872b0b061d3c3a587450e6a588423c8125033a067c2d285b9069a561447f8f248b7308dc05294708b4b13ac294c5351ab911ee002852908f611f691e85db05c511ee29480050e5600441789621081211e4a5e923d033e176c39796230052160c3b883cd2a620d3423d86e308fa3bbc47f95851a0a0bca23ec47d09d514a61788509900e01921cfc4610cfa0e7a161c47927150746161920d0a12074226ac1d10b5e0b0a238c9871801117e2d08296885715249f24321a83e2eba178c2f1000a0c842df872b1152211c44e91330f1a1cd491e84270bb61cbc1d782e3083700a43b843218c12004419082f11152211c44e80051cd21544189841b0e5e0e7c7fd8fd30abe3fcc2e187671f86366c1dc8afe88372e14191cd9b084d0c8617888a9108e2274899800500220c8421383af241a18242a8941f230e2eac2158bac864322a4423889d22664494587941f29fe2eba178c01120ea152430842638be22f12039c2bb00e503b60bb868b1e2d02be304864c80cb1824324400580ca00142e180ed0646117c05786730836438a057d4d9082200446c784790b86180ca8c817f032a066c1ac83210a6a02bc13182992ad21bac178445f800a0c8c23c85c301da066441586730837176c0ee432381da0c4e30481fb9cd240da076c0050b860044032860301da0c4c23c9519082204940bf819503360d641908535015e1d2c3a0826328f6138c2c195690a56028c8ff81fa815f180c23c9519247a49a422d85db0bd255a48e080bb027202ba190d6211c5e2a2a189c609002203b400285c300ca588473485510c5e3fca076c0050b8606640928005002253fc03296211cd203b439a81d1058616bc6af42c39d762b520e8cebb15a103b62e181990ce60044b10860329461a442cc80bb0aaa02f42c180ec82f710443a7875b0d2216643c385550b05019600285c300c9055e0f795128197011402781de815f106cb0240658196055c23c800500220b1c2b881d121c652f42ab848d035a40247f88f4f00ca11c442c885d231e16e405790210e9207940f080a302f502be057855f1e2e3f84027817a83a3055c23c86032a32032c002819503320d646c781d10e821044a6c858305320b0c178c41b29f5098e0ca84790c06546427b84f9053219d404f84bb08be13a20e8c00502ae032c23c8ff1033606543019519091a15c491e800703921a548ec88610ffe176c6c7835925ca0aec0e885e103ba581435a832108f5074617f81390dda) (q (ReplayFast.packedGroup 6 0x16fc00280ed04d605ec29a817f2486486ca4180f120ea09343b284df04e1093630482370b7e0014076826b0182490c90d948320ea03c40bf817b0a6a180c126827109a636642ab923d0e8a3ec47ee826884e306fcaeb8e2f14ed093692185bf0e9e09c42ca8cb50aae48846cc868c818308dc2df800504d605ec301913d25a20fbc0ce960b01e205dca3080f30182014e35e84df09a24eb402940c18c120014301826b046e16fc076817b227a0f9404a92d1033e06741f7960b01e25184079824d2a620294060424d849a515c57895d705c9093626980a5049a0ab204ac74f0eb609c42ca8cb50bb6488404a8786846f03b43048551046d08fe14480bd047e1a0c02282a8855b3eb476a8fb321be3eaa153c74f0ece166a138c74f0ece49a2135c4790c12154423c80ed046d01b60369176846f39a47d74137895a3c6208ec2a7055a010c05840ed800a0d2a032c74f0ece1662002c00500ca08dc9e040a38dc6543a04fc26b1c1501961678005080603b411b9531013e0c1c1ea85c30b5a4a7403280a30d6a077409285db0e8e48f2051c775140e028c138406580ca39a426a40ed846e001409b80b92332027c18980ed08f216fc39582e3023a184a09bc005046e027c1e480ed05e204da18dc04508d10b9655d85f105c90c1e5598ab904eb17cc4ec405d8e9e1d9402e94bd04ea4752172cab314f21872167c2370c5a00120bec47925f205f2144c7410d5909ee8d28da505e9030608c85bf018105f623c86032a1e05f48a786ca84eb01acac2426f81f603e42674239801e08e41cb426bab0a4752134cebb06b1093626f95850f910656104819d042213e432a417d88f2215a0bdc6030a5a14ac93484f70d421bba074d52121c5027e0028237278208dc002809f0b7e5364316819501d21a7c35f40e98c1200140748237013e170c316819526a616fc0be8e690aa202dc83a82e529b219fc12680b702ee05ec10f8f2f1e5209ec6f94195813e16fc11b80050c12170c20180e902fa02e473485510c5a02dc83a81950eba1e041748f8104d258d40bd419582fa08dca6c8005032a09367cb872f0dba0a643b64195813e16fc11b80050c12170c074817d1cd2154431680b720ea281c0bdc0b702f60e420bec09f0b8616fc304800501d208dc31680b708060f243b0824d0ed21e042a88e6902fa39a43048551216505f61748ffb1fea3c247098f8106da09e45c7417b82ee3a047988089043d027e0028237013e02e40028403046e06541ea83d329b203a40be826f08f248f4a5e85db29c205ea0cac73f04e9028e051934482fb001411b8403013e4bca092c7810cc61dba08ec5db0bb240d204fc237024a001419e84030c12180c135855108f2546408e8307000a08dc092860904d6154408e84790a6a03a483a94d9067a100c16787730eea14840be82990e5e176ca9682bf21c605fc0bd8195051201fc051809f2b46518406781310f9e44dc138912906350a260f38db509d105eeab092430d19047630184792a32100c1e4842904ea05ec08e42758e821d2421a411d87aa10a41e4860308061dac91e811d0bb617a4a7d877d2c4909be1ea841e84d708dc2a48ffe84d309a472d826b20d909a613a8e3e847708ec137831d051209a471d855f1c890a26719855f1c5109be13a826f205e40ac2af902884773314144823b04d6398a144d07720de157c835417b8d721ad491e85e902f509c62f5828904e2554a144cf8504d23e72139c2890a6239941399078886b160c3c043078d6a07742c185db0f021d1c1834125800a105c11b8403024a10c2167d4d90ee61c243a082990b06077415f8e72824b001420b860503da08dc20183c90ba2067421a94d9024a48f420b81ed0806176c16782e12c4910d600280e9046e0cf46d6841f816e182412682e50aa239a40328fd31e122d94709441b836a37a20dfd2351bd238340df8e1481830abc23c80c0873f18f432286be873b066ca9743919d762c9a1acce2f180508de3ca8004838b07bc8ce4155846e52ac8af40e9800a1e546d985fb06325104244872903ba1b7407485bf0cea45c423f877309d207142cd40e9800a1e541c88db301d21d8405c40e9800a1e54201839127ee17ec0ee8db30e521224a2089f3078a07ac1ce80e905761054b0282cf06b2180c0aa859881d302dc73486090aa254b407494071c9e2cbc057439d87a61ada1c8d42500090df65a485af16890c7611d8e4081d713ac27280eb08d10c1e3b787730ce20c1a18dcebb17c101c690c807109d90c1e30187730b2a48f424186be85bf0be433d82f2826f00149fb8137062602e41e9953105bd0bc6002833d026e54c418982df8c8212347d384791fe247d442f88bb0b7e40243018597247a490c3a4875326461a14810901101b2226a09bc1eb000a100c30284171b5a174418980e1033a16fc7b4813708f2107a167d39f07ed070601381c1019909de15e84c28343167c3a6859682f715549cf94fb0179049614c871129f503a6074800d1bc104769cf85950b3212148ca4119a30a1d8c3a5869f2bf6166a061c253060d018e0af85b109821832008c5b102be18341b78823115100160088005023a04648c38aa70c062b9c1898da70b7e030a008c119002241d40bd8005800a1cac08e86090a92049417186130bb6176403141258b42189208ec119024a) (ReplayFast.packedGroup 6 0x12bc6d34359ab4e2e62161c11102f90916a22800083b71b6429e80e91022510a074c5f31102182a006cd070f11000612293cb001a03a41228ad30a92001400086090c2222745d683c5226e44cc0f58471040644a43c6878f01ee05fc39a86e3196a0e5ca5185130f2a076a122c24501d2000494e9075078a54ec2f2424581d20034122898715050916074800d0c3a16c44c38af481d303a49e5800d000235840748c01168e091465385b52c5d09162a680a30b6232b2074c2450be2003400080e917a509160008d61001a091458f86e9235e16c46134245801a0b0ca0f8ebb11d214d413f87e911020912161c00d283e3aec47485350a861fa444082c3048b080c894860f01ee05fc122432181ee21c4371850d09de32d218ec0d516f10be623c8096857f1534adf42458b4256fa09dc3ed2a8d02be39783c90edd003600685f3015e27641be85b50b6232a2057c53d00021e540068609027600142a880af1b9e076c2f98ebb0489076e30185fb288236cc7b38729041a076c2c292c0848b03c41ac8ec4827700042f98ebb027603a63ca80e882772c142038795027617ccb178390826b02fc2c182f905ee0afc4dd8245017900362df84790c0654640008795080e04d41cc831d000a0c840f5800c863b00043ca853d06390e6609a8001078a0c8629e85f30c2222748998ebb160a16c419041358b7e00043ca9008801b27cc2fd94411b663d9c0ed820d258208742f6800d026a18ea04bd133226e180c8809129012e1e321cbc611113a44dc30191011aba44a404bc5e7012d0e462f98ebb16f50d6654780d5172d0d5e16b84ff0a1504ee20b813a863b15347ff413b9ffe10cc09d8804860f16d49a842f18a86307a172c543179507064dd81c08473002c11c40c99aa60322168c7351335012602482d0859f0f3c31f404b800a012a156c667125d0a66301846484d317c48584237830e0eaa08ccc53117d0006134823702320a6400082ad0a860b0e67486e90b625862156c543194d000608c85350b7e025411b8269053200042df809501ee0a5c47487e91102080c7758c268003043c00042998a6a2d1c13f85bf2a4e1ba404a83dd051303dc8a1427f8a862d8a138c005158d09ae3018474849b11e430191372266080c89480f702fe543c8a786e32a86167a051d4a1235e03dc05142378232093411b42698a7a0462126c53d193e507c4748881047f3bac66e42378a7a2d6a08cc24d046e046413493cb0a3e2d1c2f98611104246c46ae889d115203dc3718735226e211c894817f047e01f45a0423f8bf61cacb1195a7047e2cd2134c119046e093c308889d226e0804582424f8be62eb208cc24d046e04646008b170be61f84308424d846e2d0c08c8bff193e17cc28f4237846e3aec2f885f30bde15fca9383fb199508fe2238582846f4f6475d41f588a2113c29d41f384022d6a0bec54d2a1d04660be8119000218141cc8b05175a1f846d341c981ca05d20bec17d000106fe2f981a38be22daa0bec605073205ee83a8eba823304645d4831f000104660008605073212fc5e140ed8db24f92075d5290ad103a630185fb290652c4a208db305c605e490d86770e52155c0ab84f7041a0a64b0940c185c60296a5c8178813f02fc8af409582fa1d0422d405d8c0a0bb402e80e301ba040c079820a80bb1814176809506fe03cc081805c812b102c0b881f480030014000931a80d71ba4569405da27a0fbc3298e9680a7068c6f14043849e01340248de2800308dc23c85bf000a0004021952101d2532caa4800d297a176c4538052808708dc23c85bf0086180c05282370b7e11e40bd8001008603b400292430e5e103402e809501e201ac08c86bd09be5304aeb8c55060d01ae3b892a9013e01acaeb94571c160c1a04fd193232a1a0204ad177290657448c94001846e11e42df80430c0607b404a800103420a9ca5e85d10bb61d141f683e52ba6148a000c043046e025408d811503da11e42df848d01da0014079872f0182148428b805d013e04643a593a70001027e206872f2ba60fcc39586030ae21dc43a08d4d0b2217b43bc926f06ae08fc32b809f04fd017623c85bf091a15c41e687652a5a01747d9827f0cb63ee2060c72f08f216fc395860303921d2c33a923d2246176c94695b0812b07b411b84790b7e010c30180050c12030489e83ed07ca0fbc39780951eaa574c1c780f3298213e4a308771196a03c40f987410b221b2a060c4790b7e180c052c1a1297a0f2c2ed874519f656c2021c00504d608dc06082550086548400694bd00a71cd43a590750a5252f42df82c301d6138c910831a808703041358603022a010c09080f30aae0682021c00501da09ac11b80c104aa093483a81770a6a046c07885bf091a014c13481bf09a60294021952d013e3ec47d48f011ef24cdc7d541bf89d206fc6d782af24660e42134c005046e0934076826b01820954078817700a641d429a811b0b7e180c1d783d90e9e1d6c052859509d2176c6d782a9232e3d9c3c38f1d07f21844454884708462e6a126c26b046e16fc301824d0ba20684a5e82c307ca176c3a28cfb0f0d0936076826b046e03047d781150b7e03cc12681c90d7a3ec47d485490cb24cd2126c3d90eca029427540c184d608dc2df860302f614d406081a10796155c371960b20ea46c2060c0c1046e))))) (q (q (q (ReplayFast.packedGroup 6 0x312a0f9c32500ee4b24b0240eb81d610742f9800103e617cc04d81f701d600040958275041a569c6d3889d230e44dc1008bf8841b569c63441f78be6000404d830527fa17cc29e8da723623aec44e86e3176244dc19a849704022e1a0f9c1230a7e0c9c01841a3819e13f40fb412b908a22046d341278bf652c4095948282270eec1d340eb822603ac00080fd0b56000409380fc82731cf42c040eb822603ac068c001060a0dc402580d0822717cc0008139034614f40f981130a7a17cc304941f11d2220400d860a834717cc29e81a303e716ac0e9c5c70c15068e28f8c1a833f0ffc1e08225088a0b5406783e1073104e66b08da7113a44dc89993bd0a7a17cc75d8001288a080460241278be620ca075c5f3013716ac4194087821a56348e74063a962486ca4140118216026a000c01100c6021c5ad8001000a2a0c59d83fd03461122000c011010e068c043801100c62d6c000811101d60ff41fd8b3b161a2d4419a80e705be045c2fd81392c4503ae00080870022018c5ad8111033e2c7c0758b3b2b4e20f48dd81270e41067e043801100c62d6c34e860f0c22168429a829104fd049e899853508be09fa043c127010e067c0f58011000217ec0f983fd03a507ce00282710afa321a0e9c00503e617c494e8c8703a6569c1dc883d2b6a19446a0811f22661b8c2d083070f1a0a5c39a829883e746ec2d8844915e9049e000801100c6021c0f983f1041a0ff45fa81271dd6321a106c011010e00041f881d30b621be20f9d3fd033d074e49f8c26838f0ff41fd8c70810f067c0318011000218240e38ae703a610642a493d919ba12048d885b111421b8c3ee8d41023e32d40bf84f9010e02f41088c4f197605c41e6823d0e5e0e4a0e9c0630022074c60b41c780c6004400081c70022018c0e9c1f3226e227411f41c787e2305a0cfc1c7033e00440028b9f0472569a0cfc0110002074c08681c707721064a66817f033a067c1068195084608e642288811dd62f4a106c2bb066a02fc192883b04a2457c1b98bb883a7071c008801f1705071e00880631785069e2a18cd4832b0ff45cf4127913a22a489b884703e6569c0ca4063802218240318127048a001454185490f2a0f146d9944116d62c7c39687291ece08342f886e110421b1493d41278022018c5864087810e0eec0e340a38f2a0b8a031c001230e074c00084150022028c2f28aab0a92101c3ca87272892309c606806317cd028e00081d3000a105402980010022074c002860920ea03c4051854910420e5c07b8479034e154409340a3872214d473480a30b622bd20e9c001067610540e987952305074e0088b830002105419d8111034e14d40e986e3215a518a0e9c1832a01069e83a8415072e46c43718329215a45e20cac20117e903ae20c810d299a067c0ce82bb066a02fc0ca8411231a0c0205ec3b506a1004600091870021019ea66819d033e02fc0f684112c0a0bcc11c81948023004403380bd163617cc075800514ee2c5429f872081d7019c0088001017a14f458d85f323621844371889f115221c443d88470586569c58e8b15164216bc22680eb15fd02f6000841500ce0044122800500a62bfa04dc09b0291019e00885f3063a019c002853d0c22069c00286092362104c2fd917704aa1b8c0e98d9e80cf14f40088da7113a44cc3c786e3226e080c89488a9108e048c18e800105fe019c05e86d92b4e24d40c482c316ba2d6406b81e2817b0c8c59c40679b4e2274899878d0e6a1e3c3719137040603dc000833506560ca41f683e506fa0aec899878d0e6a1e3c3719137040603dc894817f012e111c8bc858324de019c05e437d8aaa53a218ec53d048a0f9a0abc1572c15069e4548847025b2c0cad38b08818317ec8bb94b10182520a080cf670e5a1ca44f6939d034d020620a80538e4e01b2008c53d06fa014c00285f30002184444f88a310e21f4c3d980110102040406a86d90262132c28587010e4201fc60a844b0d5e16fc29241018c2222a4423912517e102060008053000a00442f9861111461ecc3e9889f10e245b417f831d01aa4a0436c82d70262132c286812d0dfa1c0432f808109e6040218ec00100a600140088415063a0cdc856431d8be6184445187b30fa6227c43880050c122f7c043895d026203dc067831d080a258c37e87010dc61abc3588cb517e613bc2f385dd0b7e11e428381fd103e112c47f84e8802317cc30888a9108e227c8b68a8b15421b6400895a7154d0046209879513e62ab4a248aa500222a7a1f3c5f30723184444e879507210eae17c8550824f049c19b80b687230be418941d3818e32d202dd133226e44a4778817f2a19014e6d383ab06fa0e44000853d1152211c288889f10f621c444e913307ce0fe439792b92b4e2f7c19c83cd0f1e203c371805b03a656cc02943f9ab4e2fba1f3c111081e039c19a9163022e0b7c1f381398e56014c09c858304b60ca21f3c33507ce039c6f1804d091217cc607921b0b6203aca5e844d18150b7e20782bb01ce0b7a1f3c2bb05990eae6d3824506fa0e4444e889f226621c443d853d0be600043c786e30586305466b8c19089a03ac8bb8bf1019e0f9a075c41301ce0cd48b18de30d9e056c0754399ac02378a008c3ff044a0f0416a83e10021035e06b80368723369c4548847224a0df41228b7e86fb) (ReplayFast.packedGroup 6 0x461c9fe8b8927fa09245ee8335022208b43718051065109262ea83db265901468bc85e10b86180c02883ca845b2e543c788eb108e361a04ec09d0021085e39794e303ff358c8ed83ef0326065c0b180bf283504261db8b94813b4ff404e4013a266507c6034011849200440ff9177290652440b2849f019e056c0098197239d004e5fd8beb061a304a008c24900222e5400983b7172a49e4210883d108644cc3d9878f0dc64ef45ee82c317a214e44cb4011849245dca4194910632059424f809902123a741628109029214d400882171876323c63b8c85124a1ac42268843214e42943d9822c842f0bfc1fe86d91b3a237c41e883f0dca45b44388216858b033c0a082c518ee0d4c2ea8c910b8612141ce42c58db2367441e883f226645b43c793bd05ae1b8ca4f8cd3044a318a124c3070589052e6038bfb18261ba41fe83b12b690516001814502964ff40ff93fd014e0f5c00e8bbf2aba0fec1d88bdd2a9e47920a5c14b009207fe8c38b88829701240ff82ff02220922024d1772906524402482c90501051600182d5058a0cfc9fe80a70296301c8ed810f0326065c05f814482970cfc3748fb70296039406f837917110b161629177290652c40b280cf01ba0c2c0b98c068617140c0b98bfa85ab000c18380a727fa0b52183c2c522ee520ca4880cf05020c1ca93850307f631da183cc6b2b4e557441e8cb7090a025a16ac2d5176504962088124813f20f42e1805b8882016a04ecb9517660edc43b401d8e5e027404f801d1cf50b7e827809e803b00740b34249971249e40098ba50492569c30185c3107a20fc6d5913306c6025c8b688710b1a1e3c15b858f042e1b8c25c42d58dd2549ca0f887707ba0fec47383af177e205ca189418858b2ecc93c9526810f473c20c810d0326065c04380bf05a904962e182c50249027e19a82bb013d00462a6801085ab029c19c814485930264a4b40598152016215ec54d053b172c3cd427f8a7254120b3c16702de009a04fc09d013d096615e941a84932e245ee8ba5047f5654ad340c58bf251ba059d3ab1ef64f4c33b87970bee101c6cf8f670dc20314063864b0d8a02ca10ac73d1695075e39e8b10825b17dc14e406da28e1e32001c00300da1e5415889f316250206a27883e80db000c5b08081151203d45ab83fb084a20f4899806d230e507c5a6406d80062a2407a843716de2c4c5ab83fb084a210c3d985410fa645dc067813100da01fc116883d164a54ec5a6812d2aca0cc4173875b24662cca096d13722520c8c1d594b48103000c5b08b6f010204b436c95a7107a2c4c8999177063e033ca1e82148103000c5b08081025b2cfc9fe8b128103000c5b783fd164a569c41e883f226e44cc8b688712a4e1e343c791290e6a1b940bf808116d252f4a5a40818db214e410b4003800604b404087970bee3dec9e984070bfe131c91c862705d61d7405c833d05d242d413f412d8f2e4f4c04093ab05de10fa040c081025a2c349ee823f0f2e17dc26382d5160a0b245068a74825b02049e98f7b0cee1b8436386c50c961e5c2fb812c8103020458680811606075c040823f01e23a4c7bd93d30cee1e5c203944904923d9c2fb825885931e5c2fb8aff053b4f140ea4259898e4ab45838b0116161ac41128eb0810302040ebc797279d02ce059812d83ae4eac0f585ff28a617b414e94b9299651642ac40b3882a4f0c21984312ba24de4459832e8007000c05940c18bea1134367830b0add02ce05980c116722d0c58482b30f260d1c58d881928a629fa060c0b301822cecad58b46818302cc0608b3516061e4c1a38b1528a654ec53d40c1816603044bd834b047e5782060c793016617dcb16944106321cb437086c528a60d2c26386d905aa0b7c85e90a70dd211345a440b3816604b40608b0c825b1e4ca298b0c816704b43c982c9016504b69dc82c915fe0b24096883d226644dc3c985f704061e3c07b86e30bfe131c2a782590a5a188c1f283e90b762324af242c9a2d603063c980c0842f44cc3c6878f0d1e44dc894820300be1ce40c48363042e0ad41ab80d501ad09663c187850cee1b843628374816708fcaf4400380061e4c0598b47161a50241a38a832a762c7a001c003063a10442fb8e930f261e1405986cf16b62cb45418b51124a210c3d984c72b7a2d8a001c3310bee0c1c0018e930f2602cc0ee8b5b163e2d4412c83fb07620b22191c5411f5d0c1e1838b0c863b1e4c2a785f727720c1c58f85ff0c4655742dd8b6c860f1e4c059430186f62dca059d29f01650b7e9f28b4485ab14e42a08a80816717dc16a80b308223a4c2fb87850f0619dc2308177082217dc3c286cf1e2e13647f0821f0a0211349f28b4885ab17dc05993db082217dc3c2878327be0bac3ae8fbd05d20cc405b827fa4662c0211fca7501aa2c0a10ad3bd16ea4ee45a542098cd20852075c54915a5014e02980eb00020b5466f8031003e30a45ea93fd19120ff4a93823e8137105c093405384fe105c04d948322ee52c44b889f31a22014c90d81330411026e00080eb04fe0b7c83a809a85bf105c0938bd484ff03ac000827f05ab16ac04d85cf027109fe6148201226e22747758cf0848b1524555423fa30e32ba09cd3bd030e04e211ec8e50f62455a09dc13b1f2d08e63ed80bc84231cf46ad420d87fa02120fbc7670eca)) (q (ReplayFast.packedGroup 6 0x1c7c31886330e061c142c1908d027e1d5435380d9210e41f40a1831b0232169c8ec408ba0f2560c270407f802206b40a28013006e04eca92872f27fa10445d98b9504a601fc04580cd26fe11a405d86df0bb20bd41f7814a819b004c2088037028a1cbc00881ad2a4a4ff45d98b9504a601fc045835b019a044c099918504be4adc34f825d265201dc62f81510ece0a9c274880b19de169c6764151a13a423c7a98f2321221fec84f4133a0b2419482d8f1b0ece1d943a7905f20c2419c25487aa822705d41c180172b0d03360098411006e051409d872f002206b4a9293fd17662e54129807f011603341c987670eca1d3c08991852652317c2748bd082274094832905b1e36417c83090670952086a066c1ad237e05d400b835504ba0e3c832905b1ea21d9c3a7818720be230c2af8cf48117002c072824104ba0bcc82c83f30eca0e540208e2480ff0044009813b27fa05140d680370e5e104404596230bb2055409982e726fe058c0a887670eca01fc8c2940d265213a4123843917a101fe0098411002206b401b813b27fa1cbc04596230bb2055409982e7028a54945d98b9505ba4dfc0b1815125de07b499c8767044617742ed825302b205fc10380cd01e6060403f827d1002200c89988251086044c1ed84232b8506067cd8181037a38220c0ca4117b5054601b96230bb204ec7aa83ed06aa05420b1d37f035a54945d98b9504a605d41c1801704ba41cc8358eb30a0a2f5a099c133237e0e541c983ed06aa058c97741338ba20fbc17d81330415055601b808b2c4617642ed8011002604ec9fe8145035a2e5439781ed0822002c0728241188a097417d83f307de52ac1ca85d10ece1d943a78041112e1a0c38a81f70b2a294c23f8bdb0b662f42045c013027600dc39782e90822022c1ca83ed1ac5022e009801102764ff40d68155006e1cbc00982e90822004409d81ed27fa05145d98b950dba0b8404595830eca002c020825d0689022e0d69363038a0ddc0ba91ed0016010412e8d510cea1d8c11d9551011633b20acc15908ad052e17b8f2501ca052a0b1d575017d05568df91da829746fc2e8413b802604ec1a0803727ae1e5409dc13b1712004400f8bc880cf019c75b4145806e00440d68013067e1cbc1e68e7b1da605541aa80e70391019e2fa9099211e109c27e855d290d00de142814b02762efc008813b0026051419a82bb035a00dc0f6810d083201cc192806707be473a01bc3fb006d05160a2814b82762f220a2c14502762efa0a2c13b07f6549c5d940c1828a16cc06040118026000ca158010820752a48278102820f058c2ed85d90ba2082c1f68107020606a40ac413ba7fa004a09cd14128c9042611b81870b4e08e202ed48322ee0c646d982310502050409e872d04be354435f875d2846139200dc3c9080e1c9c397813a80331e549db40138026006400d8d611901006e00d8d610031006e0a58013003204245e48b6100ba339c672801b0aa604e2084c0191ac200648c380131982329467083ff0db22f248bb80cf075100660848181035a060c00887950e4e0fb400c41839cfa052a0c0c109050a052e0d680108213004c0848c81029627cc5d2414b80260a146404109830204240a589f317110606084814b03020cec0c641818296042400183c913e63e5c7b3922704021f9c3f4881711d22ecc15986e910361e441848b9507360d0c84d414b850a04260098b61183a04245e482010fd223a43f1887b10e2060c2fd96230d9e507c652955d2a02339c37182c319ca336c0a28ce08213004c60e8b611982205465282010fd223a41da88f719ce1e3c37182c319ca336c2d98a4c8027004c64583fd0212004c0a58c2b07724cb46ce8cf3107a0fc471c8cb082970ff449f8109883a0042009c013174a004c20e80110772007c5fd8109230e571c635410987720f6c1fd94ed18ee01746484013883a00441fe801302120ee4210932d107a2f7471c83f1176504261fe8037927e2e22009c6d9083a0044009918722ee033c18f83fd287a32dc1dc932c802717ec36c83fd083a004401b96232b4e20f441f913710e221ec009820107724cb40888c31063230bc0a28109184905162fa827f0b6602f42e981a2821316fc2a6847902fa4a342714013ab4e20f489b841d0022080400940bd8a72238201bc6d907fa048c021810905fe569c41e883f108244dc8b6881d10e21f741008c1307724cb40888353033e30c45f58339063230bc0af88f906de1c5c1138db3028a00dc1b980bd03860944427807f0eca0aa201bc9bd02fe0604a5e8c2504fe113401b8eec828b1d343a78e888213569c41e91370402052a06bc0d704fd010e20985fb2896010a04ec44d218900460088ce1000602746158109230e322c1fe8cb105661ba46c88809107a10841d783b1076e333c62e872f2a2a358c8ed83ef2b06058c111945f283502760088ce1000602746458109a7fa2f5a04ed55d19e6569c41e9133012e1e3424287352396127c5eb4087866a0aec043404981ce040c1bf8197038100460018011009202746288c810db22f248bb94832922033c0ad880d198101260088003009202769fe8bc8809302746528049179102765e4809d070a307204ecc810db207a45e48c81056645dca4880cf19820ffc1a9938e8023000c0a28011013a08b49fe8108845b) (q (ReplayFast.packedGroup 6 0x3aec29e81948193000430480c8820b18446d3824481931cbc20680c908e60b3c2fd816d133a19ec0fe8f670dc2532c91384f719690176016800d00ba000409f85c3079e1cbc9ec809501423aea04ac4790a9a025405484e5021604149bf8167072504fe00293d90f6a04fa02ec05d16fd04a6374829a81d7014c5af40a18a7a069a02ed491000100b602480a100922b3464c8049001a2ff42a48ba700ba07a44fa85f10b4638f42a9882105b6227444f80fb01f2062c899887110f621ac64b84f103461e3c3c686650dce1cdc01681f504de142c36a84dc80bb012402e804b01432e9c9fe805d8092017464d800d17fa3264045c0c31c7901760248ba70092022c64980a11932170c1ea87950086221c8bb94412012377c2d78c95098a30f402e8348811701245d3804918ca0ff4050804301162b34a41917719324f2c140809901d602d464d40eb8b86066c0f283d72a5a30f41a287651c45022e1fe8049028a3262016c451005a15a2024c0a1001a01242d6808a815f14f4075401b8032006a045c08b13e60f3c3048baf0f2a3e5c051872f0be23d9c2ec85dd175a489c29e8d5d10421cd407b80af0eda14bc2e592ad07a21542045c9f316f50126050800d011601246c98b7b025255745d841299b26093c5d6853d1b4e38bc8d88d5d113a05fc3718735226e170c395820502510126050800d029201245bd41558a6e078a024cba92aba2ec42e1824f172e2ebc02483fd237646f441e85af0a6a44cc14b8baa82a3064416d4149a9220282064c5c30621022e045800d01922dec547824f0a92184444e91370291032604584730141022e045824f151e15245cb86111152211cad38ba88117003404580a101920d2c1e785f102a22b042a48d5d2aba38bc39a82d1006205fcacc41518be20d2c0b683cf0e5e0b3c6f1899d0446033c3678ddf05ae202440888810c1e366c427408b97fe2fb460185f101161c820a5c5c11d0d0526963804a828b17c422440c9994232b42c48c668187227489b92c6814300340298b17000255745a5408b8a922a8a03fc3fd0df10126ad38b96801b0124006807f0116354c649408b9aa652445d4407f801a01240458d6100fd022e024800100a629f45a385491696028407488e9277901fe0298b428093022c6b0808b00fe003406180c918da01245da40c380fe00340298b4e811701fc0a4808b028a003456d8573156a0014182941f11ca239c4148817082e181c2e8913d02fe03dc39e80c28293022c0a2800d00fe00146a98cbf27b232ec65e853f0b46074a0a2c08b1aa601fc0068c6d0193038c65d408b801a01fc04580c90267014c583410f81b64eb4139408b95b6261c2f88cbc80ff003404581331ac201fc1e7840d0e5e043c3038d6323b6085c1f683ef2b06064c0cb8145126e574c9bf81730a6a072c27c941b029214bc29586352b9649320a2d3d9028a507c47488810c16168c66e80e318f9051666f80e318fd050e5cd80e3178504ce045800d026504fe56280e315cd04ee14b80308267354ca488a93178617cc29f941f11d222040e88bc50c16168c5e341138be2261a045c00d00a63fb4a0f88e91102369c5ad40378dd20a22006c00d011600dc089808b001a014c5a04113870a2e9a045c037011600343218385177a507c8ed88e502fe1ec439e8d5b1775039663a85a318e501260c28dbd0ac205942ee80488117003401b8053160e2d449fe80e3166d0036006803701ca044c0458bb1175e046639e93bd11ca1ec418b8d5a822703940298b470be6028429e860b113a44cc10a878c81cb01fc00040a1814216ac2d88cb281432d242d18b4a801b00dc07280a127fa014c0008b0d03ae2c442f9853d0dd20034083c5a3161d0396072941f11c623948b687b100fe0f3c39794911ac6476c1f683ef2b0605fc0cb89370446059ca0d80cf02062e841088ba282070ff416940e58e5e014c072899d22ee1b3c067943d167603b629e93e481cb2c3458180e38a7a03b2050c4091ac607fc1f6816f04820f3c1c6407f8b8601fa045d15328ba038c06e810680ff040c0b78103033202840ef4077ac4246ec1fe8a8c806f022c01b804b00ee01fc56684732c422b4c066c53d064d01fe03b8037011601fc21e8a9080ff11ccb1089d9152d01de01b804b011601dc03f843d174d01fe2398549049e0c9a03bc07f130e17c421e8bba806f022c01b8077159a5244547407780ee56ac5614077a92256ac5464037811600dc03b854929222e5c12787208117014c04580cd00962d1c06cc5c71b4d033653e8549166a0ff48de80bf8be22d22045c053011602ee13a8a828117014c03f89870be22d4a01bc03700ff1cbc21586cf133a41d44c3407798ca152439085f1193100de4c395270be20ff4639403583ce0e2c3ba4025a00638640de8f0e80273c2c77c81b71bd100460098411006e04ec0f6801105760cd4012810d083201cc9b18387064a0eb407280bf0d4a095c03b8583051a0c042ec95b0802304ec6b080bb0022004c09d93fd006e06b40a2952500fe2ecc5ca8253006a395483494511e4d00d617185d91aaa1ccc397835b08220ba40458395006a0fb427040bb828a004c01b8011035a4ff403f911d04ba54946aa87330e5e0d6c5d98b9504a641e4834803585d20bbc163908b1d6a40c43348035046a1fb43f991d71182) (ReplayFast.packedGroup 6 0x178a03bc02f00ee020404685c30c12569c41e9137226644a4101817f01ee1e342e6873508f2528caf1878e811b170c1fe9483296245dc06e8281097602640f283af084620f424285cc810300dc04085e501ae2aaa040c03700be30340178077290645dc0ad82810132066c1fe85c303ca0ebc1eb8be7044a0d4c040894880ab36cc38b81ad0246520c8bb8fe11f1e056c1408229044e089402a80991c4202343dc917b08ba1164253826880ef01dc0918031006e08fc09180310bca0ff439091bb0a7e587203bc07700620ff405a929d019902d694e8037016a2ab203bc077005e0ff418c948322ee0a0404c955d097a021439085350a860a7467540cd8a2a183cad38119107901de01b85e500ee08346144077806e16242f283fd016a309a017c077006e2dfc0668a930a9200bc07b82631041033603b802f173603dc08881291751024ea0f802c80ff211cafe4077805e03dc02f80cd040644dc41e95fd06b100be03b80370c1201fc0d6805f15262ed45cd8b7f01e22f0c2f9853f01aa184474a889f114603ec8b688710fa61ecc5498bc301aa3abc75083ff12e6154436c82d90746123409884451d4e1c0437e82d70a160adc01780930eee1a1c4ab87b91d561c6426d407780ee038c02f8b9913a22e7a071d07501af0ff42244077806e01fc5458a8d2c42569c41e80770e4244dc89985a10a6a150c894878d152a15dc09d40bda5f61f5c8a7407f81c601fc0a18ba880ff038c03f8037017a2f142d185af01ce2dfa05ec0e3178a038c01b8b7f05fe2f0c0718b9b04c6183c44f897300be2ed443d8871113a44cc89b8123235e080c89486e3017a2f040be93bd178d02f636c844d017a035c2e9815d0ad1046689b9133054244a2081c3b1222d038e066807f20ea038c1fd8103010a2e7a081d07501c6159c28a90750c22569c6d3883d2c360b9489b8d0d057d038e02f8bb9041a2e62066c037021605ec5bc407f80fe41d42d0860f113a44cc9de85c3178d01fe2d090750ace168402f8bbb00fe2e62050c0ad0d7a0aac8c284e8807f483c657403b883207b4a4185fb0826367c160803b07ed008e007816b007e008a01bc03701420954a549177082617ec6cf80c72ba2520c0b294b1230e07b402f8607028e22d40a593a1039e07347b392270e1e178497d888b0ee102861c280378142017c5dd8ba107fe00dc6d68bc5230e549c5d7403781422e840668bc5082e461c5d782b30c0e00dc89e40cd81422f6402f80a31775028606691870be202840718dad1752261c54940e38142354c2f8890f006103368c3800d07f602840a283fb2a4e2a3a051d3bd225a57f2050d187001a028c050864317b102869de88eb108e57f405040a3a30e190c08c8bb11746038c5ea40a19ac22f1202fc0cd0be217bc081835b00be0034024806701462fdc0c0816d1bc60b3c0678223014230620c0d5ab16fd03361ad805f003603342d180672922040c0068b8482070d6c02f955d003503361ad805f0c3a0122050d5a729ce040a02fc0672922461c02f8b790142168402f8ba10b4616bc5d18b9d173e11e46d385cd1139028602f8067174217c468e889d226e44cc1e78d5f22524ef40bf80cd1745017e8c3805f021602845bf817b87fa02145c140a19de6019a02fc0a107fa017c34e8da717a5017e17f85f107fa07a4ad38449237646f441e883f108e14f489b91332252080c3c782190dca1b9c37986f522661e3402f81e906c6062439c82b501fe1f1c27a84cd09b6175c22a822b0ab619b2050c06701422f14898817b0bde028a050c72f0be2019c0bd9131022202842d085a30b5e039e5e380e71781028603391310be204441e7860f235e357c44e88a30dc61cd4433955d178e170c04b817d0ee211ac5e080a117861abc25b417b8e5e019c1e7817b0a92184444e91371de6357489487352aba366c1d28bc71f523e4c2e1828b069d05ee3978067079e10345498f97014610543ca85d90bba512454b95471b4e0fcc44e95e522f2440206bc6d901ad05269638c7e81cf153414840cd8b860a0a064c26f057102562f88e3d0aa64ad2033c17b06b601ac0c083350576061402981490e5e0334073955f059a0c644ce915f1bc606fc3678383012a00040648b6d01d62dc459881e9076e019a066c1752aba05d40b780cd163d06160bd835b061e01aa0c0c053029205ec02581bf012b243c04a40c3818618420bdc35b00d60524a3b80530302014c000817b0306369c44e88a92266211cad393bd1679060e000955d027d060658f8b1b0b122c520bdd55d16bd05d60008b1082df17cc58641638362106a0acc53d0a922a0a0a5c5fb116a26720a4c35b230e01aa092c63d0c721d0a04ad55d164101ae016801b00a601ac13a8b6a80d717c42d1861c803700b413a801b00d652445ea406b803604fa02ec6730d7d006e016827500ba000400d8001012a00b4a4890750f6a01ac13891af05663aec2d091430a6a1a5c734409580ba00b400680950001006e1e387950e5e049400d413982721e3a04ac3c70b8605242f28ebb0a6a0bc404a814b015236d4a8b41498bca261c555413f80a62db2085c5f11709017602e802d021615d44ec8bd482171cbca48899d00a61b3c0768b6c8193014c591405d805a003402e80c90002170c1e7872f20ea042c04a817b0a7a0b92085c0052a4e)))) (q (q (ReplayFast.packedGroup 6 0x6c1fd8085003600d4af78bac806b00640438b83003b01fc6d3401b806a006c00e82750059007601a801b1b4e22742f9853d104203dc00e913700324b1c5de82bb066a44a40bf84110b860afc6cd805b176e09ec5dd83d70b5e027200ec5f30a7a369c44e8019104203dc15d8335226644dc1e7872f003a46c46ae919b1de21b8c39a83ed22f23d5402a956b0bc2059cad8871504b6160a00dcbb9009200b400d941f11d2220471e8bd28093006419a955d17aa0b7c5c8809f1b0d00d600c803516fa014402482751705014600c83351706042c29e8d5d23621cf43718111170e0ca400e8050812b168c04a40a9800203aa050c15900050266000813e811f014c0b7407383da01ca046c7950259022e39f837c810300b464e406b858e006202fc35b00d5006e1ad801a80930d6c024405581be0962029c1ad00a500e633c8178806f00e41044035810e0032017d13703d2080c064882e8033006402a8037006a2e8200cc02f006a00dc02f8c7307aa1e5400c8fcf076630e201bc08100aa00da040c035006e00bc1ea8405085e017c3ca804322ee51044438019046204f4367825f01b630cc0768c36806f00d42f88037010200bc8e4841501162a343da8b96811700bc8e484150f2a006401783d517162e5c04583b304a62e8caab9078810300bc02f91c9082a00b413a8c70806f020402a8037006a2de2040c035005e00dc02f8bef07aa101c3ca8019085e2f7c5f683b304a61ba42d440598dc600fa02ac05f005e1e54304805903f500fe27c8cb4806b015401f802f00be01643ca85cb07aa101c8e48a45082a02b48b886bd224e00d415583e3242501663ca85cb07aa101c021917728da510452284151bbe028202ac03f005e1e54189403f80aa00fc017840507aa10bc2d0805f110e1e5400c948322ee0c641188281027a050412f81e5021e066c03c84e518ad015602c8055010200bc1ea81e900be101c3ca8019085e4ecc1ff8f8f1f9e08941ae920f1881016601f85af00aa0164040802f07aa07a402f84070f2a006421793b32aae023405480db07fe3c845c6408d9f1e089440a8c3e80ab00dc01783d5080e0064217805516ed0166040802f007e00dc02f84070f2a00649d980592176315a040c02f07aa017c2038019085e00b40408b8e80ab02045bd403f807e00bc3ca85c3201100fe02f802f007e023c02a83ff22ee033c2f986d90a7a076c074860b1022227c222887110f614342e9948302b6101c1ea8795003210bc6d9832d18810156a4191770502033c0ad83190a7a03a447493bd19a2023405a8cc6807f023c04c803700be00bc18c8043080a01540f4803f01160f541d0842f195900fe1ff840507aa0d4c217803e80ab30a43ca80548133017c01b8c0d1996022c666405987aa01642e580a907c607940a781aa811f00bc2038037035a017c1ea8795003210bc9d98d8d20123f3c7c785cb011e02641b283671e2e40841f1937303b21d7412e8fe11c42404409b8fa6811f042c047860f06ba089444f93b117c102665dd808b1779023e0168be301031ba409c40778aa2242a017c077006e02045f88c7b0be600bc562853f0c22227489b86092362357489482030dc61cd40bf80f701ae0522017c02f00ee020463d9483296245dc63e815b02ca033c06e8281011a31e406680c2810300dc0178077011e020404c8031287617cc02f86090632034c06a8ae90a7e1b646d3889f1a9e0c848d840d5811e1b6401b8077005e020404785f303d617ec04c80310b8650ec02f831901a6035429f8611113e21c444e9133226e182428684ef0406090c3c740d58be61b6429e8d5d02aa20848d8873515ca03dc37194bd0532116a069c5f31812306436c810502aa227c60a916d098a11145f240a78a7a034c6d34099aaba01dc01b89151831020602f802f011e01dca4194b122ee0c640ad80cf01ba0a0404c80c30b8612ec05381e501020354242897881ab32e41868c4c818700dc01780770186520c8bb828102b60c64067807701c602d406a40e3aaba338a06ac08d2aba3362061cc19122a306a047c08f005e01dc01b8c172aba00c418c8cdd0b8601dc0478ae700be32ec01786090186313c262854519aa15442d78ff28187104c1338225069e0e22047c02f00be01dc65d8043290652c48bb8cdd01ba0a0404c808f0b8612ec05381e5189e02041128cd50b5e3e0a047c07719ba337c01b80770116305a03bc0771b4e22a442395fd018501de0478077158e030c1fd8145190d030e04780d500ee017c3048c71158617cc29f88210c2203dc44e9137226644a43c7878d02fe1b8c39a80c30062035e2e188308187035402f807718e217cc0478ac30a7e030a047c02f00ee017ca41917702b60a0406780dd0132023c2e1819b03ca0ebc04080d701c60fec095842281c7017c639808d18dd035e0e38c87190617c42d78ec0811f035c29e807701aa035c04785f300be03940a88c7481af017c06a8077038e31c40818c8881ab01dc01b8bf501aa2a8429f805f011e2fba06ac02f006e01dc5fa80d517f2170c01b9483296245dc5fb815b019e0374140808d097602645f9808103c9035601b805f17de2fdc71e807f80fe22a2066c0810a1d02d604c82bc814f029ca4040778b1201da046c5f30a6e11342d792c510e221ec8ef4081a9060594a5885b70ada) (ReplayFast.packedGroup 6 0x412540a18002549204fc00115b102760008aec8133000457c409780022bea04ac00119dd024e0008bdc811f0004673408780023092042c0011711020e0008ab0810300045b0407f8002336a03ec00115c501de0008b5680eb0004660407180022c4a035c00116d1019e0008aca80c30004599405f80022f2202dc00117a101660008bbe80ab000454e405380022e52028c001157d012e0008c5880930004544403f80022eca01dc00115e500d60008caa803317dc00c403380de122a00ec00101e900460008010801b0004017800d01fa170c00e85fb22ba2b8c00680fd0b8617ec8ae841304aa367c01f86e32be100be016800d01fa170c00e85fb082609548ae8d9f0002338464085410db2016446f402d801a03f42e1812f003a00b400680fd04aa104c2fd8425107a367c89995ad007d00b600095da803b003407e8489001a03f400e8561022e472c25d826d004d007600680fd0912003407e8075003a170c0389176803b003407e85610b86103c13b84bb2af6528c34881f9090a05ac0b281c08037000421b400da9220034a028793001b006c006918700025574609401b80363bcc006401b8146003400d80012aba307200dc061007500663c981dc801b50b400680192922020200cc0190ae210f400d4019801a52440008c132a762b8a006c00d088600342b88019003745dc20985fb1b3e031c9bc95d129060594a5881eb0c0e00d40a385ed133a49c40e7870f0ab23d9c3b8925d1a0601da00cc43d001b028c00640058f2a0012006c00d27c60034000835b05090036a168001183a33845768ca503d2520ca0f854119ca056c47188e927ca154c2fa887b106e1b3c27d84c8800b0ac4000c00d230e0014033802d0036000400c8a8b021600ba00cc0050066019a002c01d000a0004099800500022eec00080050be201445484005803a001400c800100b60342002c005003a014c00c8049014600c4025800d230e0152029c0190002014c000802d0b462f1202dc5ab020d015600080550b6216d42888b85179a0be441e405580022c0c57f8b0f2b4e17c42d7883d0e422c2c29a824c80a72c242d88bc4803300640298001005a05d200cc00120ea20ca002c407001a105400c833329e9000602980010246001407e805b00aa019c05083270be6028c5a8405b801a461c0008123000a03f402a84130bf6019c0f5800d00b610543ca96251b6604043ca93c10019016eaae8b1a80ab0004019800d003201842f280518a920c9c0164033aaba00b2000c01d00660004019800d2aba461c53b400180020c12019c00d003200cc030802d08e65574552403380660126051802c80670064006942900c200b4aae8aa6805b006400d804a801b014c024800d005a354c02a400d80920144019824f005a003452c8ba880a30124019801d151d0126016809b006600b4024801d14fa15240068b43017e01f2019c05300b601440198113161d01460288033005a358453a805b805a354c028c051006600b400695ef04c6261a028c03300b60074028405b805a0034af7801b152500ce016809b005a00cc00695ef0092044c5ae4033803a00b40248050805b0074016402f970614fc193402d805a00bc2f28105113a44cc04985e514b2014ca0f8b1717fe0064a148b7a805f00b4551941f11d22204017804b003229dc7758aac805f00b4551941f11d2220471e8aac805b00cca9d8053005e2d1c00c802d28522eb2016c02d193e4f2c52c402f800a00bc07e8bb0805f098444e9137225202bc2f9882101f203ec8d88d5d0d1e00b402981e90e6e04640c5857925fe13c4017892d00aa296420985fb00fe1e543c18b490e2e07d404a402f81f203ec01689d100b6006403581e90be6098444e811925fe13c489b91290316227c43d802d28522ebc4b2802e80b701ac0f485f304c2227408c92ff09e244dc894818b113e21ec01689f9194200be0fa8569012a05841b0836b005d00ce002830503d2016c47d8ad3015e369c2f988211aba46c444e889f0e6e1cec3729137023221ec894818f031615e497f84f301fe1f1c26684db0daa114c05380330ad22b5202dc005060a4a7413a861d0b462bd2028c0530175012621e8018800b00040028018806b05940f68607028e0e0417e80c71169008ea5482fd0332008a00ec01d288a00d400d955d00bd007600d8035003a5574054401d806a006c0c180350036019c0008053003a55745aa40358036014c01a8b1f0002036459140359ac2006c029803500922c7c58d8da727fa145458a4049a30e014401ac01b00ce014c01a8b1f1636007458c4035806a006c029804916b603640544049803601240478053161a08345814049866a106408681ed003600040248d40806b014c00d803500a6006c02d807f96b609d45a1405f8002014c5a582750131016e00d808f07f6014c00d807d0a7a549c5a34055961a09d458240518036017c000948309ae020c8ed4049857607ca01ac05f001a2c6200dc019285600649fe801b00922dfc01a801908220cd415d8bc30be614f46d38d5d2362208444e87350dc603dc89b919b0b8e44a41f68bc702fe025c223848500a1012600d8019010e00d65d482751785006e00d803520ea0fec042804880a3472c045813480930fec08195fd0d3a2f5441e861105f20b9201ac049003600d4af7824e8093)) (q (ReplayFast.packedGroup 6 0x52c490d80d302ae0684032851308f2023c7e14001835a0002029c7950246014c052c0b300b9014e3ca85fb080a1e0c00d9199288e02e2002c0a5000a2bd490a83050212014a052c06115bd028670687691c29027e7a380771e7d024e00293bf02d202ba023c047275502168d49276808f011c2a780a480e337d403f8df080db01c4036808d0116397a038d0c31cb60254868406d9cae019c86340639ed602347b1403f807e434a02fce191fb201f47f44059811a0224879403f9cc2023486440398142384a01acfc11f7e01dc7e340118022018c002801d0072017c01a803f010900d6031805f000a007401c8059013e0ec449f8093227601b401a91e5260601c201fd527007d028e385876c80c70044053403b8076028c040400180e20044002801b0f2a00040bb80a31e061d94786875b1e26196c3b38f0b07b2099c3a7800700b23c0414f8287052637a477f8efd00d606dc031835f1e0e11e49fd8030814f02d400240a380760ed403a40a19fea02547e9409d813a383c70b80771c21027e0518058813b02747eb807d1fcd027604380951fa1026e2e18314813314640544029895600a204bc6b1005102562568028811f151c014408d894e00a2045c4a5005102262588028810f12840144083893600a203fc499005101f624a802880ef124c014407388da00a2035c4b50051019e259802880c71274902402f824600ba030ce93001900ee1dc803a80bb006c002405b8c3618549bd4055813603140d2401383be004a024c53900510036008800c80870044002403b876201da01ad5b500bd008e03a891b011d007e27380d50051003600e8005800a01542fd800d22a6012400f873d030e030c04b401f8092027401a801f0105003602a89f3000b001404e807d00aa003402483bf07f610840218005013a00ec02a800d107a44cc3c7941f0dc6027c0118d41023e01cc1ef8232808701f40028055013a0034024809702be0efc1fd80830c32108c018883d107e0264438887b01820be4014403b800a027403e8055001a01241df83fb0076010c18290ff0175010e002809d00fa0154006804907f6008c49f80828077019c002809d00fa01540068049077e027ca918d9c805300a402d804300fe004405a803a80b71e4ca2985f927be52c48bb94831b6651040218e930b921d843ae921f1a76135c07780b1233248cc05c82af1899010e021805d0022029c051805a80bb0044053841d00760074014802f00d6144441e91370402021a02dc0230129010e0218053a826000a021c029083a010c1fd83bf068e108c41f881d0f2636cc38b801f1842057c47c40439d261e4c65c8029068e302ca2980431d262b72009c013000501461de816301590006038800100b1010e00f8003005210740919491005d00a602d85f71d261e4c5db802917021804046822f0c4e2f045858177077e031c110402980b617dc3c993e11616016c2fb80cd179e3a4c5db8bcd005202fc5e0402980b63a4c0bb8b0b0bee03340ea8028807301641fd805e806b008c0184029834a087c45e8ef88047008ca4180528047014c0288039004600a400d87670e9e02f2014c04301121064031918500460144091803909ae00a49428053013601741a680a115e23924030803480bb010c044841900c64614241802300a2048c01c84d700524a141f680530556047402681790136048c1a5808b0912160c21688c28087022420c8063230a120c0118051024600e426b8029250a0fb4029809b0196006c3ab87630eca022c248863700ba010c15240cb833a582a05ec8c32c15018e02980390046018c028801b00a617ec01c80230c0a06842f38156805302241f280230072487c02980510246006c2fd80291b3d02260938052807f461c01f406181120182029c053017a047c065803f0046000c1da805f0dd20fecada40cb816a014205ec053230e181401f8e432bde017a029c03900b10146008805500460044024803900fa026c04e83bf00a235041fd8421107a38e404f40518072008c031403980223fb48c3801d00aa520c0118049013a0ee404f860503da01541768171024217ecb1186cf0dd2109c41e884322661ecc3c586fd0e6a14d405e85ed09f2009c079848504d5008e22194a9007206642e181e503c2010408a81730aae207c29381b90236008c33994a704ca53fc6d6805f007e01641d883fb2bfa35c47c98fc9107a0c0c9dd4039a9fe0f5c0cc80390b861a442de802300a6472c0a380cb297a166ca54851d2a5a00fc02d82531f363e642518f9480731d3c2e18199295200e49f6862b0bb6147440f4039a9521d3c39a83d729fe0f3c3218dad01ee006c04e807d013e0144a69883d2bf900a624485fb0c0e52f423c85bf033a0384a8c8de3005200e206ac0d50cfe248486540db9e92036c70c404b9b92012a06dc1af1e1d03664bd801081af153c00840138026035c0d781bd1e89035e70a81b31bf5035633f80d5094e123c73b40d59cda126c87240d38aae05e2068c601019f17dc16540cd8f264f12064ce9302f102fe2d380be818f18043c985f70c5216ec17583e5041e145c30b40c3847a1e3205fc3bf02be244205dd187010502d63ca801a815f3a4c9f1960a815b0ef46fd81bb1df1012e6a18cff035e356201ac07f006a10ec02540a98a2617b2000c0012be9000e0008002814f) (q (ReplayFast.packedGroup 6 0x1564325863d0ec21b8401e400983e207ac0f7804b223a009a003c513001e002c52f8d6f0bd9001601780d7018600cc2b58645001e35bc2ac8098800700043aa800701ae0044044801d000a000c06180b707a600c43238f3a800700043b087690022000c04e400581ae00440008769005602743b08003a35600f2000c0890012001400e8003000203640c380308013008c00880090102491c2c3801d1b9217b427c800d0022007404480d921ed0036008801d001200dc9228029011201e4464800301b20aac009814f009a009a002c009003a000c0088089000a4b6c4638015001a07ac88e80ac802b00440448009118e4b6c00e802d005e447406c8038801b00143b1808100ba00240088089118e005496d875d003a000c06b80510a26026488e84d700b61c4c2058d9f27fe0e7a002c009003a000c0028011001a00940288d59005e023c02180890a26026402d81530e1e028a006c0090022022400e806f0036035c0178d6d016e15ac02a8295001e003452f80988037006c00880751eda022c7ba401b800a3cfa004c03b01ae007400180050022002400d809d006a06c403b8d6d0082005c05a401b8002022406b8031003a000c004875d0ea2001c2bd8fc1036200fc783400981ae00240028011003a3cfc7a0807d013e37ec05b82a31e75002600480050022007c010809d0eba00fa004c045003a00440028003003e008404e875d0002022406b803100a606ec70e8e111c1e01cc3a880070e0a0da494c88d123460ab446987af0aca199c00e800303761d74008804904ce0f0c00d8a2700121b4403d40499a020e6c7038ed91c1101160088005003e008404e85a11f7e3f0403e80a080570044044802a8043022400e801101ae43da00fc01d0022022400f80d923a202ec010401f81b20044002801f0eba007401c803f803a01840578176803719bc35f80a71ecd00160088089003a46cc00d8005000625ac028401b80223b8400e80110036035c047803f23660224022889700a2000a022c01b0086004404484672296015a01fc04500d1006e00e80d90022006c022804f0071006e0088462801b07b40d283eb07ea0e346ac8d431ad224c46b940058042118a000c0110112006c18a800501b2012401f80010022016401240058036019406c8049007e000400e8089000600444638005001a4472002c0d9000a399a02cd40100ca0364024803f000200740018011016601843ae806d036206d402c8e671bde022c6fa405982ee4664052401b81b20124000801b00b2007a00dc01b00b31d74059401b8022019406c8049007e000400e80890006006c027937308ce015e092876c80930124a004055816e01bc96d88c902390126008801d016e00fc630833d066e558c0408048807f0224008803f01b200aa01fc01d00aa0004008803f01b205dc01c40539e0a3c1c03e8de88003101c0008065011200742188417034900fe044801d1fda0692000c0650172023c06b801d00060044630803f000202dcab1833d0093004404480b301521cb47b386e100660872000c065003a000c05c80d700a20124029809323320002024c01d000601440308176807f02e406b8415066e513421880b7080202fa01bcdc90121006e01b801b1cce06bc0dd80831eb9006e01b801b1cce06c4701807f1bfd00de03880371e5a020c797403b810202f201cc003002700140098e12806f01c406080671e5500a60448029003a225c231402981b247bc0028038804b0124031809500ce3d8200dce5b1cb201fc72f40139e1206ec7e14009801238640098fe9010e402a009cee100be002670c9017001200a400980432005004e70c8009011a3fda004c037004a360400d85131fb247dc18a8483016200247708013010a00ec3b540099b0247dc8d2851d0a2602c49c191b31dc244647648f3520aa3bdc88f8f73029a06f4109805706da002200dc01b006e43b402c802521f249147b2801d000606d43b4803e80370c5401b80250906006cb0b91b301363b8479a81af1ee5006e770801b222500de0128e6f1dc23a32012c0251cde00dc8fb8e90806f01ac01b90150027164c8d98012806f1c148d28e3100d63a148d98df70ac6025c01b406b862a162c8d980db013500967ec8025062a01ac2c591b301b500967ec806b23660092035c06b00ce026c88791a520a209e48d2905127063b1c28e91b31dea47dc7998e2b0156446a04dc09b00050246017808f248e144c048407180e237ca061c0d924c50306043807f1be502fe0bb805080ef3c3478380771e09012e0258002809338046fe808b1c05011e0408023009100060238000817b033c000405580aa000202dc05b000102ee0688000816b032400040198032000201ec03d000102ce7bd800081633dc400040afac5a0002054d3d30001029ea0a8000811f185400040898b760002040c5ff000101d63c9800080cb1e64000405d8c520002024c6270001010e31080008077187c000402f8c360002016c5f90001008e2fb8000803b1724000401b81124462008c5c5000100361478000800b023c02480048003010c05a801d001a0d6c0008081005e0042006c00d003a006c3ca8074803b00740008002803b048c006802d002100060d6801d016a00ec091805d00020dc401184272ade20f2000c603003a06b4091805d016a00ec00085fb2906) (ReplayFast.packedGroup 2 0x1d4023803b00021d8405380050006146c28e80110112232401780d700021d8417580b307ca0fa45004005800600043b080110112001400b848b014e3d9c01e4005802200bc001801d01120004002808f000e002404c8a5f090e00640448011011e00bc0018007003a000400280090132)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34213 : (runProg 6 (evenMask 217) (s34213,get4 s34213 0) p34213).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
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
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h27 h47 h56 h63 h64 h80 h102 h103 h106 h124 h126
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u91 := (R u27 Z1360 27)
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u27 Z1566 27) 29) 63)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s34213 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3508,(R (R Z7468 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R Z4394 u106 106),(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨(R u93 Z1527 93),(R Z5226 u102 102),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2412 109),Z6771,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z146,Z3713,(R Z7611 u64 64),Z146⟩,⟨Z1017,Z4741,Z1017,Z1017⟩,⟨Z1800,Z5459,Z1800,Z1800⟩,⟨(R u113 Z2558 113),(R Z6862 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z326 u39 39),Z4006,Z7770,(R Z326 u39 39)⟩,⟨Z1160,(R Z4905 u14 14),Z1160,Z1160⟩,⟨Z1937,Z5974,Z1937,Z1937⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R (R Z7190 u16 16) u24 24) u80 80),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u27 Z515 27),(R (R Z4154 u14 14) u102 102),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1345,(R Z5063 u14 14),Z1345,Z1345⟩,⟨(R Z2212 u47 47),(R (R Z6330 u16 16) u80 80),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u126 (R Z3206 u125 125) 126),(R (R Z7403 u16 16) u80 80),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3568,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4515,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1628 u24 24) u31 31) u64 64),(R Z5270 u106 106),(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R (R Z1628 u24 24) u31 31) u64 64)⟩,⟨Z2478,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2478,Z2478⟩⟩,⟨⟨Z178,Z3760,(R (R Z7642 u24 24) u64 64),Z178⟩,⟨Z1033,Z4769,Z1033,Z1033⟩,⟨Z1828,(R Z5535 u106 106),Z1828,Z1828⟩,⟨(R u113 Z2612 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z347,(R Z4050 u14 14),(R Z7847 u64 64),Z347⟩,⟨Z1191,(R Z4930 u106 106),Z1191,Z1191⟩,⟨(R u103 Z2013 103),Z6070,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R (R Z2969 u60 60) u62 62),Z7224,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R Z559 u91 91),Z4202,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u27 Z1375 27),(R (R Z5095 u14 14) u106 106),(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨Z2242,Z6410,Z2242,Z2242⟩,⟨Z3320,(R (R Z7419 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3616,Z7519,(R u65 Z63 65)⟩,⟨Z926,(R Z4562 u106 106),Z926,Z926⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5333 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2510 113),Z6811,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3823,(R (R Z7687 u24 24) u64 64),(R u1 Z206 1)⟩,⟨(R u93 Z1082 93),Z4799,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1848,Z5603,Z1848,Z1848⟩,⟨(R u49 Z2687 49),(R Z6991 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z395,(R Z4087 u102 102),Z395,Z395⟩,⟨Z1241,Z4966,Z1241,Z1241⟩,⟨(R u56 Z2046 56),Z6170,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u124 Z3033 124),(R (R Z7298 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z585,Z4235,Z585,Z585⟩,⟨Z1427,(R Z5138 u14 14),Z1427,Z1427⟩,⟨Z2277,Z6558,Z2277,Z2277⟩,⟨Z3373,(R (R Z7435 u16 16) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3651,(R Z7572 u24 24),(R u1 Z100 1)⟩,⟨Z985,(R Z4649 u106 106),Z985,Z985⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5398 u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u49 Z2527 49),Z6834,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z281,Z3881,Z7733,Z281⟩,⟨Z1125,Z4832,Z1125,Z1125⟩,⟨Z1864,(R Z5720 u102 102),Z1864,Z1864⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R Z7076 u16 16) u80 80),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z479,(R Z4131 u14 14),Z479,Z479⟩,⟨Z1317,Z5007,Z1317,Z1317⟩,⟨Z2151,Z6270,Z2151,Z2151⟩,⟨(R u124 Z3094 124),Z7354,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z614 u80 80),Z4318,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1477 29),Z5194,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2318 109),(R Z6719 u24 24),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3460,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3527,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u1 Z18 1)⟩,⟨(R Z771 u80 80),Z4426,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1531 93),Z5236,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2435,(R (R Z6780 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z159,Z3726,(R Z7622 u64 64),Z159⟩,⟨Z1021,Z4746,Z1021,Z1021⟩,⟨Z1811,(R Z5475 u102 102),Z1811,Z1811⟩,⟨(R u49 Z2577 49),Z6867,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z332,Z4012,(R Z7781 u64 64),Z332⟩,⟨(R (R Z1170 u24 24) u31 31),(R Z4910 u14 14),(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨Z1946,Z5994,Z1946,Z1946⟩,⟨(R u113 Z2921 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u27 Z524 27),(R (R Z4163 u14 14) u106 106),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1350,(R Z5068 u14 14),Z1350,Z1350⟩,⟨Z2220,(R (R Z6341 u16 16) u80 80),Z2220,Z2220⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R Z7407 u16 16) u80 80),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3575,Z7491,Z35⟩,⟨Z901,(R Z4526 u106 106),Z901,Z901⟩,⟨Z1637,(R Z5279 u102 102),Z1637,Z1637⟩,⟨(R Z2485 u80 80),Z6796,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z185,Z3764,(R Z7654 u24 24),Z185⟩,⟨Z1038,Z4774,Z1038,Z1038⟩,⟨Z1832,(R Z5544 u106 106),Z1832,Z1832⟩,⟨(R u113 Z2616 113),(R (R Z6942 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z360,Z4055,Z360,Z360⟩,⟨Z1197,Z4939,Z1197,Z1197⟩,⟨(R u103 Z2024 103),Z6090,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u126 (R u124 Z2973 124) 126),Z7240,(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨(R Z563 u91 91),Z4215,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R (R u27 Z1382 27) u31 31),(R Z5104 u14 14),(R (R u27 Z1382 27) u31 31),(R (R u27 Z1382 27) u31 31)⟩,⟨Z2247,(R Z6458 u24 24),Z2247,Z2247⟩,⟨Z3325,(R (R (R Z7423 u16 16) u24 24) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,Z7526,(R u65 Z67 65)⟩,⟨Z931,Z4568,Z931,Z931⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5346,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2514 113),(R Z6818 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3841,Z7692,(R u65 Z232 65)⟩,⟨Z1101,Z4807,Z1101,Z1101⟩,⟨Z1852,Z5612,Z1852,Z1852⟩,⟨(R u113 Z2714 113),Z7022,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4096 u106 106),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1250 u120 120),(R Z4972 u106 106),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u56 Z2050 56),(R Z6186 u24 24),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u124 Z3082 124),(R (R Z7302 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z591 u16 16),Z4260,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u124 Z1452 124),(R Z5143 u14 14),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 Z2287 124),Z6578,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3385,(R (R Z7440 u16 16) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3660,(R (R Z7577 u24 24) u64 64),(R u65 Z115 65)⟩,⟨Z991,(R Z4655 u106 106),Z991,Z991⟩,⟨(R (R Z1763 u102 102) u106 106),Z5425,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2531 49),Z6840,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z290,Z3885,Z7741,Z290⟩,⟨Z1134,(R Z4852 u106 106),Z1134,Z1134⟩,⟨Z1868,(R (R Z5754 u102 102) u106 106),Z1868,Z1868⟩,⟨(R u63 (R u56 Z2796 56) 63),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨Z491,(R Z4135 u14 14),Z491,Z491⟩,⟨Z1323,Z5016,Z1323,Z1323⟩,⟨Z2158,(R (R Z6294 u16 16) u80 80),Z2158,Z2158⟩,⟨(R u124 Z3098 124),Z7370,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4334 u102 102),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1486 93),Z5202,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3465,(R (R Z7456 u16 16) u80 80),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3533,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z22 65)⟩,⟨Z776,(R Z4442 u106 106),Z776,Z776⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5241,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z6784 u16 16) u80 80),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z164,Z3735,(R Z7634 u24 24),Z164⟩,⟨Z1025,(R Z4755 u14 14),Z1025,Z1025⟩,⟨Z1820,Z5494,Z1820,Z1820⟩,⟨(R u49 Z2587 49),Z6875,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z336 103),(R Z4022 u106 106),(R Z7802 u64 64),(R u103 Z336 103)⟩,⟨Z1177,(R Z4915 u14 14),Z1177,Z1177⟩,⟨Z1950,Z6018,Z1950,Z1950⟩,⟨(R u113 Z2934 113),(R (R Z7198 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4168 u14 14),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1356,(R (R Z5079 u14 14) u102 102),Z1356,Z1356⟩,⟨Z2231,Z6350,Z2231,Z2231⟩,⟨(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3591,(R Z7500 u64 64),(R u1 Z39 1)⟩,⟨Z906,Z4530,Z906,Z906⟩,⟨(R Z1655 u80 80),Z5298,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2492 49),Z6801,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z189,Z3773,(R Z7663 u24 24),Z189⟩,⟨Z1042,Z4779,Z1042,Z1042⟩,⟨Z1836,(R Z5554 u102 102),Z1836,Z1836⟩,⟨(R u56 Z2647 56),Z6953,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4068,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1228,Z4946,Z1228,Z1228⟩,⟨(R u103 Z2028 103),Z6114,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u124 Z2987 124),(R Z7271 u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z568,(R Z4220 u102 102),Z568,Z568⟩,⟨(R u27 Z1414 27),(R Z5109 u14 14),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨Z2255,Z6510,Z2255,Z2255⟩,⟨Z3333,(R (R (R Z7427 u16 16) u24 24) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3637,Z7547,(R u65 Z71 65)⟩,⟨Z936,(R (R Z4595 u102 102) u106 106),Z936,Z936⟩,⟨Z1730,Z5368,Z1730,Z1730⟩,⟨(R u113 Z2518 113),(R Z6822 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z250,Z3848,Z7706,Z250⟩,⟨Z1114,Z4816,Z1114,Z1114⟩,⟨Z1856,(R Z5632 u106 106),Z1856,Z1856⟩,⟨(R u56 Z2737 56),(R (R Z7068 u16 16) u80 80),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4102,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1254,(R Z4982 u102 102),Z1254,Z1254⟩,⟨(R (R Z2082 u102 102) u120 120),Z6210,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u124 Z3086 124),(R Z7320 u24 24),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z599,Z4274,Z599,Z599⟩,⟨Z1456,(R Z5152 u14 14),Z1456,Z1456⟩,⟨(R u45 Z2299 45),Z6630,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3394,(R (R Z7444 u16 16) u80 80),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3672,Z7582,(R u65 Z125 65)⟩,⟨Z998,Z4675,Z998,Z998⟩,⟨(R Z1787 u39 39),(R Z5434 u102 102),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2550 113),(R Z6847 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z297 u102 102),Z3976,Z7748,(R Z297 u102 102)⟩,⟨Z1140,(R Z4861 u106 106),Z1140,Z1140⟩,⟨(R u45 Z1879 45),(R (R Z5796 u102 102) u106 106),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u56 Z2841 56),(R Z7116 u24 24),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z502,(R Z4140 u14 14),Z502,Z502⟩,⟨Z1329,(R Z5036 u106 106),Z1329,Z1329⟩,⟨Z2189,(R (R Z6305 u16 16) u80 80),Z2189,Z2189⟩,⟨(R u124 Z3102 124),(R Z7382 u64 64),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4351,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1491 93),Z5211,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2330 45),Z6755,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3491,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3542,(R (R Z7483 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4450,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1593 93),(R Z5261 u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2469,(R (R Z6788 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨Z172,Z3741,(R Z7638 u24 24),Z172⟩,⟨Z1029,(R (R Z4761 u14 14) u106 106),Z1029,Z1029⟩,⟨Z1824,(R Z5514 u106 106),Z1824,Z1824⟩,⟨(R u113 Z2602 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z343,Z4027,Z7818,Z343⟩,⟨Z1181,Z4924,Z1181,Z1181⟩,⟨(R u103 Z2008 103),Z6046,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2956,(R Z7214 u64 64),Z2956,Z2956⟩⟩,⟨⟨Z545,Z4190,Z545,Z545⟩,⟨(R u27 Z1368 27),(R Z5089 u14 14),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2238,Z6374,Z2238,Z2238⟩,⟨(R u124 Z3309 124),(R (R Z7415 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3596,(R (R Z7511 u24 24) u64 64),(R u1 Z43 1)⟩,⟨Z921,Z4535,Z921,Z921⟩,⟨Z1659,(R Z5320 u106 106),Z1659,Z1659⟩,⟨(R u113 Z2506 113),Z6807,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z193,Z3794,(R (R Z7672 u24 24) u64 64),Z193⟩,⟨Z1065,(R Z4790 u102 102),Z1065,Z1065⟩,⟨Z1840,Z5598,Z1840,Z1840⟩,⟨(R u124 Z2668 124),(R Z6974 u24 24),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z386,Z4079,Z386,Z386⟩,⟨Z1233,Z4955,Z1233,Z1233⟩,⟨(R u56 Z2042 56),Z6142,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u63 (R u27 Z3012 27) 63),(R (R Z7294 u16 16) u80 80),(R u63 (R u27 Z3012 27) 63),(R u63 (R u27 Z3012 27) 63)⟩⟩,⟨⟨Z575,Z4231,Z575,Z575⟩,⟨(R u27 Z1419 27),(R (R Z5118 u14 14) u102 102),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R Z2266 u60 60),Z6538,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3352,(R (R (R Z7431 u16 16) u24 24) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3644,(R Z7567 u24 24),(R u1 Z90 1)⟩,⟨Z969,(R Z4600 u102 102),Z969,Z969⟩,⟨Z1735,Z5377,Z1735,Z1735⟩,⟨(R u49 Z2523 49),Z6830,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z269 u14 14),Z3866,(R Z7722 u64 64),(R Z269 u14 14)⟩,⟨(R Z1119 u24 24),Z4821,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1860,Z5711,Z1860,Z1860⟩,⟨(R u56 Z2750 56),(R (R Z7072 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z455,(R Z4123 u14 14),Z455,Z455⟩,⟨(R Z1304 u91 91),Z5002,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R Z2133 u106 106),(R (R Z6234 u16 16) u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u124 Z3090 124),(R Z7341 u24 24),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z606,(R Z4286 u106 106),Z606,Z606⟩,⟨(R Z1460 u91 91),(R (R Z5172 u14 14) u106 106),(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u109 Z2313 109),Z6658,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3417,(R (R Z7448 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3707,(R Z7587 u64 64),(R u65 Z129 65)⟩,⟨Z1005,Z4735,Z1005,Z1005⟩,⟨(R u103 Z1796 103),Z5454,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2554 113),Z6853,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z302,Z3986,Z7754,Z302⟩,⟨Z1145,(R Z4871 u102 102),Z1145,Z1145⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5958,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7173 u16 16) u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R Z509 u106 106),(R Z4148 u14 14),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1341,(R Z5058 u14 14),Z1341,Z1341⟩,⟨Z2205,(R (R Z6314 u16 16) u80 80),Z2205,Z2205⟩,⟨(R u126 Z3198 126),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z720 u80 80),Z4377,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1500,Z5216,Z1500,Z1500⟩,⟨(R u109 Z2359 109),Z6761,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3498,(R (R Z7464 u16 16) u80 80),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3512,(R (R Z7469 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z4400,(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨(R u93 Z1528 93),(R Z5228 u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6773,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z147,Z3716,Z7612,Z147⟩,⟨Z1018,(R Z4742 u102 102),Z1018,Z1018⟩,⟨(R u103 Z1808 103),(R Z5464 u102 102),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2574,Z6863,Z2574,Z2574⟩⟩,⟨⟨Z328,Z4007,(R Z7775 u64 64),Z328⟩,⟨Z1161,(R Z4906 u14 14),Z1161,Z1161⟩,⟨Z1940,Z5978,Z1940,Z1940⟩,⟨Z2893,(R (R Z7191 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4155 u14 14) u102 102),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1347,(R (R Z5064 u14 14) u102 102),Z1347,Z1347⟩,⟨(R Z2215 u47 47),(R (R Z6333 u16 16) u80 80),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u126 (R Z3207 u125 125) 126),(R (R Z7404 u16 16) u80 80),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3570,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z31 65)⟩,⟨Z883,Z4516,Z883,Z883⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z5271,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨Z2482,Z6793,Z2482,Z2482⟩⟩,⟨⟨Z182,Z3761,(R Z7643 u24 24),Z182⟩,⟨Z1034,Z4770,Z1034,Z1034⟩,⟨Z1829,Z5536,Z1829,Z1829⟩,⟨(R u113 Z2613 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z353,(R Z4051 u14 14),Z353,Z353⟩,⟨Z1194,Z4931,Z1194,Z1194⟩,⟨(R u103 Z2016 103),Z6074,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2970 u60 60),(R Z7227 u24 24),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z560,Z4203,Z560,Z560⟩,⟨(R u27 Z1376 27),(R Z5096 u14 14),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨Z2243,Z6414,Z2243,Z2243⟩,⟨Z3321,(R (R Z7420 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3617,(R Z7521 u64 64),(R u65 Z64 65)⟩,⟨Z927,(R Z4563 u106 106),Z927,Z927⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5334,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2511 113),Z6812,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3826,Z7689,(R u65 Z221 65)⟩,⟨(R u93 Z1083 93),Z4800,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1849,(R Z5608 u102 102),Z1849,Z1849⟩,⟨(R u49 Z2693 49),Z7009,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z398,(R Z4088 u102 102),Z398,Z398⟩,⟨Z1244,Z4968,Z1244,Z1244⟩,⟨(R u56 Z2047 56),(R (R Z6174 u16 16) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R Z3051 u91 91) u127 127),(R (R Z7299 u16 16) u80 80),(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨(R Z586 u16 16),Z4254,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1430,(R (R Z5139 u14 14) u102 102),Z1430,Z1430⟩,⟨(R u124 Z2278 124),Z6562,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3375,(R (R Z7436 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3652,(R Z7574 u24 24),(R u1 Z101 1)⟩,⟨(R Z986 u91 91),(R Z4650 u106 106),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5403,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u49 Z2528 49),Z6836,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z284,Z3882,Z7734,Z284⟩,⟨Z1131,Z4833,Z1131,Z1131⟩,⟨Z1865,(R Z5732 u106 106),Z1865,Z1865⟩,⟨Z2787,(R (R Z7077 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z483,(R Z4132 u14 14),Z483,Z483⟩,⟨Z1318,(R Z5012 u102 102),Z1318,Z1318⟩,⟨Z2152,Z6278,Z2152,Z2152⟩,⟨(R u124 Z3095 124),Z7356,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z615,Z4326,Z615,Z615⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),Z5195,(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩,⟨(R u109 Z2319 109),Z6724,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3462,(R (R Z7453 u16 16) u80 80),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3528,(R (R Z7474 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z772 u80 80),Z4427,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1532 93),Z5237,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2456 u47 47) u64 64),(R (R (R Z6781 u16 16) u24 24) u80 80),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩⟩,⟨⟨Z161,Z3729,(R Z7631 u64 64),Z161⟩,⟨Z1022,(R Z4751 u14 14),Z1022,Z1022⟩,⟨Z1815,(R Z5476 u102 102),Z1815,Z1815⟩,⟨(R u49 Z2578 49),(R Z6868 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u103 Z333 103),(R Z4014 u102 102),(R Z7795 u64 64),(R u103 Z333 103)⟩,⟨(R (R Z1172 u24 24) u31 31),(R Z4911 u14 14),(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨Z1947,Z6001,Z1947,Z1947⟩,⟨(R u113 Z2927 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z525,(R (R Z4164 u14 14) u106 106),Z525,Z525⟩,⟨Z1353,(R Z5073 u14 14),Z1353,Z1353⟩,⟨Z2224,(R (R Z6342 u16 16) u80 80),Z2224,Z2224⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R Z7408 u16 16) u80 80),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3577,Z7494,(R u1 Z36 1)⟩,⟨Z902,(R Z4527 u106 106),Z902,Z902⟩,⟨Z1641,(R Z5280 u102 102),Z1641,Z1641⟩,⟨(R Z2486 u80 80),Z6797,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z186,Z3765,(R Z7660 u24 24),Z186⟩,⟨Z1039,(R Z4775 u102 102),Z1039,Z1039⟩,⟨Z1833,Z5546,Z1833,Z1833⟩,⟨(R u113 Z2617 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z366,Z4063,Z366,Z366⟩,⟨Z1198,Z4942,Z1198,Z1198⟩,⟨(R u103 Z2025 103),Z6094,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u124 Z2976 124),Z7257,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z564 u91 91),Z4216,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R (R u27 Z1383 27) u31 31),(R Z5105 u14 14),(R (R u27 Z1383 27) u31 31),(R (R u27 Z1383 27) u31 31)⟩,⟨Z2249,(R Z6466 u24 24),Z2249,Z2249⟩,⟨Z3326,(R (R (R Z7424 u16 16) u24 24) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3632,(R Z7530 u64 64),(R u65 Z68 65)⟩,⟨Z932,Z4571,Z932,Z932⟩,⟨Z1712,Z5347,Z1712,Z1712⟩,⟨(R u113 Z2515 113),(R Z6819 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3842,(R Z7696 u64 64),(R u65 Z233 65)⟩,⟨Z1102,Z4808,Z1102,Z1102⟩,⟨Z1853,(R (R Z5618 u102 102) u106 106),Z1853,Z1853⟩,⟨(R u113 Z2719 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z405 u80 80),Z4099,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R Z1251 u120 120),Z4973,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u103 Z2061 103),Z6190,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u124 Z3083 124),(R (R Z7303 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z593,Z4262,Z593,Z593⟩,⟨Z1453,(R (R Z5148 u14 14) u102 102),Z1453,Z1453⟩,⟨(R u124 Z2288 124),Z6586,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨Z3388,(R (R Z7441 u16 16) u80 80),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3663,Z7578,(R u65 Z116 65)⟩,⟨Z992,(R Z4656 u106 106),Z992,Z992⟩,⟨Z1765,Z5426,Z1765,Z1765⟩,⟨(R u49 Z2532 49),Z6841,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z294,Z3886,Z7742,Z294⟩,⟨Z1135,Z4853,Z1135,Z1135⟩,⟨Z1869,(R Z5755 u102 102),Z1869,Z1869⟩,⟨(R u103 Z2829 103),(R Z7095 u24 24),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z496,(R Z4136 u14 14),Z496,Z496⟩,⟨Z1326,(R (R Z5022 u102 102) u106 106),Z1326,Z1326⟩,⟨Z2159,(R (R Z6298 u16 16) u80 80),Z2159,Z2159⟩,⟨(R u124 Z3099 124),Z7371,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4336 u102 102),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1487 93),Z5203,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2326 109),Z6750,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3467,(R (R Z7457 u16 16) u80 80),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3536,(R (R Z7479 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4443 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5242,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z6785 u16 16) u80 80),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z165,Z3737,(R Z7635 u24 24),Z165⟩,⟨Z1026,(R Z4757 u14 14),Z1026,Z1026⟩,⟨Z1821,Z5510,Z1821,Z1821⟩,⟨(R u49 Z2588 49),(R Z6882 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z340,(R Z4023 u106 106),Z7803,Z340⟩,⟨Z1178,(R Z4916 u14 14),Z1178,Z1178⟩,⟨(R u103 Z2004 103),Z6022,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u113 Z2939 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z539,(R Z4170 u14 14),Z539,Z539⟩,⟨Z1357,(R Z5082 u14 14),Z1357,Z1357⟩,⟨Z2235,Z6358,Z2235,Z2235⟩,⟨(R u126 (R u124 Z3302 124) 126),(R (R Z7412 u16 16) u80 80),(R u126 (R u124 Z3302 124) 126),(R u126 (R u124 Z3302 124) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3593,(R Z7501 u24 24),(R u1 Z40 1)⟩,⟨Z907,Z4531,Z907,Z907⟩,⟨(R Z1656 u80 80),Z5313,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2496 49),Z6803,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z190,Z3774,(R (R Z7666 u24 24) u64 64),Z190⟩,⟨(R u29 Z1044 29),Z4785,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1837,(R Z5566 u106 106),Z1837,Z1837⟩,⟨(R Z2652 u60 60),Z6960,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z382,Z4070,Z382,Z382⟩,⟨Z1229,Z4947,Z1229,Z1229⟩,⟨(R u103 Z2029 103),(R Z6122 u24 24),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u126 Z2990 126),Z7273,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z569,(R Z4226 u106 106),Z569,Z569⟩,⟨(R u27 Z1415 27),(R Z5110 u14 14),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨Z2257,Z6518,Z2257,Z2257⟩,⟨Z3335,(R (R (R Z7428 u16 16) u24 24) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z87,Z3639,(R Z7551 u64 64),Z87⟩,⟨(R u27 Z941 27),(R (R Z4596 u102 102) u106 106),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1731,(R Z5373 u102 102),Z1731,Z1731⟩,⟨(R u113 Z2519 113),(R Z6823 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z260,Z3849,Z7707,Z260⟩,⟨(R Z1116 u24 24),(R Z4817 u102 102),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1857,Z5638,Z1857,Z1857⟩,⟨Z2744,(R (R Z7069 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨(R u65 Z441 65),Z4103,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 (R u27 Z1255 27) 29),(R Z4984 u106 106),(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨(R u45 Z2084 45),Z6222,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3087 124),(R Z7332 u24 24),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z600,Z4275,Z600,Z600⟩,⟨(R u124 Z1457 124),(R (R (R Z5158 u14 14) u102 102) u106 106),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2306 45),Z6638,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3395,(R (R Z7445 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3674,Z7583,(R u65 Z126 65)⟩,⟨Z999,Z4676,Z999,Z999⟩,⟨(R Z1788 u39 39),(R Z5436 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2551 113),Z6848,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z298 u102 102),(R Z3978 u14 14),Z7749,(R Z298 u102 102)⟩,⟨Z1142,Z4863,Z1142,Z1142⟩,⟨(R u45 Z1880 45),(R Z5802 u102 102),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u56 Z2843 56),Z7120,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z506,(R Z4145 u14 14),Z506,Z506⟩,⟨Z1330,(R Z5037 u106 106),Z1330,Z1330⟩,⟨Z2197,(R (R Z6306 u16 16) u80 80),Z2197,Z2197⟩,⟨(R u124 Z3103 124),Z7383,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z715,Z4352,Z715,Z715⟩,⟨(R u93 Z1493 93),Z5212,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),Z6756,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3493,(R (R Z7461 u16 16) u80 80),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3563,(R (R Z7484 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4451,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1604 u91 91) u127 127),Z5262,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2472,(R (R Z6789 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨Z174,Z3756,(R Z7639 u24 24),Z174⟩,⟨Z1030,(R Z4762 u14 14),Z1030,Z1030⟩,⟨Z1825,Z5515,Z1825,Z1825⟩,⟨(R u113 Z2603 113),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4030,Z7824,(R u103 Z344 103)⟩,⟨Z1182,Z4926,Z1182,Z1182⟩,⟨(R u103 Z2009 103),(R Z6054 u24 24),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2966,(R Z7215 u24 24),Z2966,Z2966⟩⟩,⟨⟨Z547,Z4194,Z547,Z547⟩,⟨(R u27 Z1369 27),(R Z5091 u14 14),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2239,Z6378,Z2239,Z2239⟩,⟨Z3317,(R (R Z7416 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,Z7512,(R u1 Z44 1)⟩,⟨Z922,Z4536,Z922,Z922⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5322,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2507 113),Z6808,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z194,Z3799,(R (R Z7681 u24 24) u64 64),Z194⟩,⟨(R u93 Z1070 93),(R Z4792 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1845,(R Z5599 u102 102),Z1845,Z1845⟩,⟨(R u124 Z2669 124),(R Z6975 u24 24),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z389,Z4080,Z389,Z389⟩,⟨Z1235,(R Z4957 u102 102),Z1235,Z1235⟩,⟨Z2043,Z6146,Z2043,Z2043⟩,⟨(R u63 Z3016 63),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z579,Z4232,Z579,Z579⟩,⟨(R u27 Z1421 27),(R (R Z5120 u14 14) u106 106),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u124 Z2274 124),Z6541,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3355,(R (R (R Z7432 u16 16) u24 24) u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3645,(R Z7568 u24 24),(R u1 Z91 1)⟩,⟨Z981,(R Z4602 u102 102),Z981,Z981⟩,⟨Z1736,(R (R Z5383 u102 102) u106 106),Z1736,Z1736⟩,⟨(R u49 Z2524 49),Z6831,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z270,Z3868,(R Z7726 u64 64),Z270⟩,⟨(R Z1121 u24 24),Z4827,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1861,Z5712,Z1861,Z1861⟩,⟨(R Z2759 u62 62),(R (R Z7073 u16 16) u80 80),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z459,(R Z4126 u14 14),Z459,Z459⟩,⟨Z1307,(R Z5003 u102 102),Z1307,Z1307⟩,⟨Z2139,Z6238,Z2139,Z2139⟩,⟨(R u124 Z3091 124),(R (R Z7342 u24 24) u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z611,Z4294,Z611,Z611⟩,⟨(R u29 Z1469 29),(R (R Z5173 u14 14) u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2314 109),Z6666,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3432,(R (R Z7449 u16 16) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3708,(R Z7596 u64 64),(R u65 Z130 65)⟩,⟨Z1009,Z4736,Z1009,Z1009⟩,⟨(R u103 Z1797 103),(R Z5455 u102 102),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2555 113),Z6854,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z305,Z3993,(R Z7762 u64 64),Z305⟩,⟨Z1146,(R Z4884 u106 106),Z1146,Z1146⟩,⟨Z1930,Z5962,Z1930,Z1930⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z7180,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4150 u14 14),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1342,(R Z5059 u14 14),Z1342,Z1342⟩,⟨Z2209,(R (R Z6318 u16 16) u80 80),Z2209,Z2209⟩,⟨(R u126 Z3199 126),(R (R Z7400 u16 16) u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z721 u80 80),Z4378,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1501 29),Z5217,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R Z6764 u16 16) u80 80),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,⟨Z3501,(R (R Z7465 u16 16) u80 80),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3524,(R (R Z7471 u16 16) u80 80),(R u1 Z10 1)⟩,⟨(R (R Z750 u31 31) u47 47),Z4402,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,⟨(R u93 Z1529 93),Z5229,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2421 109),(R Z6778 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z148,Z3719,Z7613,Z148⟩,⟨Z1019,(R Z4744 u106 106),Z1019,Z1019⟩,⟨(R u103 Z1809 103),Z5468,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2575,Z6864,Z2575,Z2575⟩⟩,⟨⟨(R u103 Z330 103),Z4008,Z7776,(R u103 Z330 103)⟩,⟨Z1167,(R Z4907 u14 14),Z1167,Z1167⟩,⟨Z1943,Z5986,Z1943,Z1943⟩,⟨(R u49 Z2895 49),(R (R Z7192 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z519,(R (R Z4156 u14 14) u102 102),Z519,Z519⟩,⟨Z1348,(R (R Z5066 u14 14) u106 106),Z1348,Z1348⟩,⟨Z2217,(R (R Z6334 u16 16) u80 80),Z2217,Z2217⟩,⟨(R u126 (R Z3208 u125 125) 126),(R (R Z7405 u16 16) u80 80),(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3572,(R Z7489 u24 24),(R u65 Z32 65)⟩,⟨Z894,(R Z4518 u102 102),Z894,Z894⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z5272,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R Z2483 u80 80),(R Z6794 u24 24),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z183,Z3762,(R Z7646 u24 24),Z183⟩,⟨Z1036,Z4771,Z1036,Z1036⟩,⟨Z1830,Z5537,Z1830,Z1830⟩,⟨(R u113 Z2614 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z354,(R Z4052 u14 14),Z354,Z354⟩,⟨Z1195,Z4932,Z1195,Z1195⟩,⟨(R u103 Z2021 103),Z6078,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2971 u62 62),(R Z7231 u24 24),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R Z561 u91 91),Z4210,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u27 Z1380 27),(R Z5097 u14 14),(R u27 Z1380 27),(R u27 Z1380 27)⟩,⟨Z2244,Z6422,Z2244,Z2244⟩,⟨Z3323,(R (R Z7421 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3618,Z7522,(R u65 Z65 65)⟩,⟨Z928,(R Z4564 u106 106),Z928,Z928⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5335,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2512 113),Z6815,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3829,Z7690,(R u65 Z226 65)⟩,⟨Z1091,Z4802,Z1091,Z1091⟩,⟨Z1850,(R Z5610 u106 106),Z1850,Z1850⟩,⟨(R u113 Z2708 113),(R Z7015 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4094 u106 106),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1248,Z4969,Z1248,Z1248⟩,⟨Z2048,Z6178,Z2048,Z2048⟩,⟨(R u124 Z3079 124),(R (R Z7300 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z588 u16 16),Z4255,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1439 u60 60),(R (R Z5141 u14 14) u106 106),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u124 Z2285 124),(R Z6565 u64 64),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3382,(R (R Z7437 u16 16) u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3654,(R Z7575 u24 24),(R u1 Z103 1)⟩,⟨(R Z988 u91 91),(R Z4651 u106 106),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R Z1761 u102 102),Z5418,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2529 49),(R Z6838 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z285,Z3883,Z7735,Z285⟩,⟨Z1132,Z4849,Z1132,Z1132⟩,⟨Z1866,(R Z5733 u106 106),Z1866,Z1866⟩,⟨(R u63 (R u56 Z2789 56) 63),(R (R Z7078 u16 16) u80 80),(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩⟩,⟨⟨Z486,(R Z4133 u14 14),Z486,Z486⟩,⟨Z1321,(R Z5014 u106 106),Z1321,Z1321⟩,⟨Z2156,Z6282,Z2156,Z2156⟩,⟨(R u124 Z3096 124),Z7357,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R Z616 u80 80),Z4327,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1484 93),Z5197,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2321 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3463,(R (R Z7454 u16 16) u80 80),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3530,(R (R Z7475 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z773 u80 80),Z4430,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5238 u102 102),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z6782 u16 16) u80 80),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩⟩,⟨⟨Z162,Z3730,(R Z7632 u64 64),Z162⟩,⟨Z1023,(R Z4753 u14 14),Z1023,Z1023⟩,⟨Z1818,(R Z5488 u106 106),Z1818,Z1818⟩,⟨(R u49 Z2579 49),Z6869,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z334,(R Z4015 u102 102),Z7797,Z334⟩,⟨(R (R Z1173 u24 24) u31 31),(R (R Z4912 u14 14) u102 102),(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,⟨Z1948,Z6002,Z1948,Z1948⟩,⟨(R u113 Z2928 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u27 Z529 27),(R Z4165 u14 14),(R u27 Z529 27),(R u27 Z529 27)⟩,⟨Z1354,(R Z5074 u14 14),Z1354,Z1354⟩,⟨Z2229,(R (R (R Z6345 u16 16) u64 64) u80 80),Z2229,Z2229⟩,⟨(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),(R (R Z7409 u16 16) u80 80),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3585,Z7495,(R u1 Z37 1)⟩,⟨Z904,(R Z4528 u106 106),Z904,Z904⟩,⟨Z1650,(R Z5292 u106 106),Z1650,Z1650⟩,⟨(R Z2487 u80 80),Z6799,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z187,Z3767,(R Z7661 u24 24),Z187⟩,⟨Z1040,(R Z4777 u106 106),Z1040,Z1040⟩,⟨Z1834,(R (R Z5552 u102 102) u106 106),Z1834,Z1834⟩,⟨Z2626,(R (R Z6944 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4065,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1199,(R Z4943 u102 102),Z1199,Z1199⟩,⟨(R u103 Z2026 103),Z6102,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u126 (R u124 Z2983 124) 126),Z7259,(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨Z565,(R Z4218 u102 102),Z565,Z565⟩,⟨(R (R u27 Z1386 27) u31 31),(R (R Z5106 u14 14) u102 102),(R (R u27 Z1386 27) u31 31),(R (R u27 Z1386 27) u31 31)⟩,⟨Z2251,Z6494,Z2251,Z2251⟩,⟨Z3327,(R (R (R Z7425 u16 16) u24 24) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3633,(R Z7538 u64 64),(R u65 Z69 65)⟩,⟨Z933,Z4572,Z933,Z933⟩,⟨Z1723,Z5363,Z1723,Z1723⟩,⟨(R u113 Z2516 113),(R Z6820 u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z244,Z3843,(R Z7704 u64 64),Z244⟩,⟨Z1112,Z4813,Z1112,Z1112⟩,⟨Z1854,(R Z5619 u102 102),Z1854,Z1854⟩,⟨(R Z2731 u125 125),(R (R Z7053 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u1 Z408 1),Z4100,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1252 u120 120),Z4974,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u103 Z2063 103),Z6194,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u124 Z3084 124),(R (R Z7305 u16 16) u80 80),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z594,Z4270,Z594,Z594⟩,⟨(R u124 Z1454 124),(R (R Z5150 u14 14) u106 106),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R Z2290 u106 106),(R Z6597 u64 64),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3390,(R (R Z7442 u16 16) u80 80),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3668,Z7580,(R u65 Z117 65)⟩,⟨Z993,Z4673,Z993,Z993⟩,⟨Z1773,Z5432,Z1773,Z1773⟩,⟨Z2548,Z6842,Z2548,Z2548⟩⟩,⟨⟨(R Z295 u102 102),Z3950,Z7743,(R Z295 u102 102)⟩,⟨Z1136,Z4854,Z1136,Z1136⟩,⟨Z1870,(R Z5769 u106 106),Z1870,Z1870⟩,⟨(R u103 Z2832 103),(R Z7108 u24 24),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z497,(R Z4138 u14 14),Z497,Z497⟩,⟨Z1327,(R Z5023 u102 102),Z1327,Z1327⟩,⟨Z2161,(R (R (R Z6301 u16 16) u24 24) u80 80),Z2161,Z2161⟩,⟨(R u124 Z3100 124),(R Z7376 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4348,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1489 93),Z5208,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6753,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3488,(R (R Z7458 u16 16) u80 80),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3538,(R (R Z7481 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4447,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1581 93),Z5258,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2466,(R (R Z6786 u16 16) u80 80),Z2466,Z2466⟩⟩,⟨⟨Z166,Z3738,(R Z7636 u24 24),Z166⟩,⟨Z1027,(R Z4758 u14 14),Z1027,Z1027⟩,⟨Z1822,Z5511,Z1822,Z1822⟩,⟨(R u49 Z2589 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4024 u106 106),(R Z7811 u64 64),(R u103 Z341 103)⟩,⟨Z1179,Z4922,Z1179,Z1179⟩,⟨(R u103 Z2006 103),Z6034,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R Z2942 u125 125),(R (R Z7200 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z542,(R Z4171 u14 14),Z542,Z542⟩,⟨Z1358,(R Z5083 u14 14),Z1358,Z1358⟩,⟨Z2236,Z6362,Z2236,Z2236⟩,⟨(R u126 (R u124 Z3303 124) 126),(R (R Z7413 u16 16) u80 80),(R u126 (R u124 Z3303 124) 126),(R u126 (R u124 Z3303 124) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3594,(R Z7505 u24 24),(R u1 Z41 1)⟩,⟨Z908,Z4532,Z908,Z908⟩,⟨(R Z1657 u80 80),Z5317,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2499 49),(R Z6805 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z191,Z3783,(R Z7668 u24 24),Z191⟩,⟨(R u29 Z1050 29),Z4786,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1838,(R Z5567 u106 106),Z1838,Z1838⟩,⟨(R u124 Z2662 124),(R Z6970 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z383,Z4077,Z383,Z383⟩,⟨Z1230,Z4952,Z1230,Z1230⟩,⟨Z2030,Z6126,Z2030,Z2030⟩,⟨Z2999,Z7278,Z2999,Z2999⟩⟩,⟨⟨Z573,(R Z4227 u106 106),Z573,Z573⟩,⟨(R u27 Z1416 27),(R Z5116 u14 14),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨Z2260,Z6534,Z2260,Z2260⟩,⟨Z3339,(R (R (R Z7429 u16 16) u24 24) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z88,Z3641,Z7552,Z88⟩,⟨Z959,(R Z4598 u102 102),Z959,Z959⟩,⟨Z1732,(R Z5375 u106 106),Z1732,Z1732⟩,⟨(R u113 Z2521 113),(R (R Z6828 u24 24) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z263,Z3854,(R Z7711 u64 64),Z263⟩,⟨(R Z1117 u24 24),(R Z4819 u106 106),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1858,(R Z5708 u102 102),Z1858,Z1858⟩,⟨(R u56 Z2746 56),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4104,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1286 93),Z4985,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2121 109),Z6226,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3088 124),(R Z7333 u24 24),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z601,Z4276,Z601,Z601⟩,⟨(R u124 Z1458 124),(R (R Z5159 u14 14) u102 102),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2310 45),Z6642,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3399,(R (R Z7446 u16 16) u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3675,Z7584,(R u65 Z127 65)⟩,⟨Z1003,(R Z4733 u14 14),Z1003,Z1003⟩,⟨Z1789,Z5437,Z1789,Z1789⟩,⟨(R u113 Z2552 113),Z6849,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z299 u102 102),(R Z3979 u14 14),Z7751,(R Z299 u102 102)⟩,⟨Z1143,(R (R Z4869 u102 102) u106 106),Z1143,Z1143⟩,⟨(R Z1894 u39 39),(R Z5838 u106 106),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u56 Z2846 56),Z7153,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4146 u14 14),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1335,Z5042,Z1335,Z1335⟩,⟨Z2198,(R (R Z6309 u16 16) u80 80),Z2198,Z2198⟩,⟨(R u124 Z3104 124),(R Z7387 u64 64),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R Z718 u80 80),Z4369,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1494 93),(R Z5213 u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2334 45),Z6758,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3495,(R (R Z7462 u16 16) u80 80),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3564,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4452,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,Z5263,Z1606,Z1606⟩,⟨Z2473,(R (R Z6790 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨Z175,Z3758,(R Z7640 u24 24),Z175⟩,⟨Z1031,(R Z4763 u14 14),Z1031,Z1031⟩,⟨Z1826,Z5516,Z1826,Z1826⟩,⟨(R u113 Z2604 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4031,(R Z7826 u64 64),(R u103 Z345 103)⟩,⟨Z1183,Z4927,Z1183,Z1183⟩,⟨(R u103 Z2010 103),Z6058,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R (R Z2967 u60 60) u62 62),Z7217,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z551,Z4198,Z551,Z551⟩,⟨(R u27 Z1370 27),(R Z5092 u14 14),(R u27 Z1370 27),(R u27 Z1370 27)⟩,⟨Z2240,Z6386,Z2240,Z2240⟩,⟨Z3318,(R (R Z7417 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3614,Z7515,(R u1 Z45 1)⟩,⟨Z923,(R Z4555 u102 102),Z923,Z923⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5327,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2508 113),Z6809,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3800,(R (R Z7684 u24 24) u64 64),(R u1 Z195 1)⟩,⟨(R u93 Z1076 93),Z4793,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1846,(R Z5601 u106 106),Z1846,Z1846⟩,⟨(R u124 Z2674 124),(R (R Z6981 u24 24) u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z391,Z4083,Z391,Z391⟩,⟨Z1238,Z4960,Z1238,Z1238⟩,⟨(R u56 Z2044 56),Z6154,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u63 (R u27 Z3018 27) 63),(R (R Z7296 u16 16) u80 80),(R u63 (R u27 Z3018 27) 63),(R u63 (R u27 Z3018 27) 63)⟩⟩,⟨⟨Z580,Z4233,Z580,Z580⟩,⟨Z1424,(R Z5121 u14 14),Z1424,Z1424⟩,⟨Z2275,Z6542,Z2275,Z2275⟩,⟨Z3357,(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3647,(R Z7570 u24 24),(R u1 Z92 1)⟩,⟨(R Z983 u91 91),(R Z4603 u102 102),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z1737,(R Z5385 u102 102),Z1737,Z1737⟩,⟨(R u49 Z2525 49),Z6832,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z275,Z3875,(R Z7729 u64 64),Z275⟩,⟨Z1122,Z4828,Z1122,Z1122⟩,⟨Z1862,(R (R Z5718 u102 102) u106 106),Z1862,Z1862⟩,⟨(R u126 Z2769 126),(R (R Z7074 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z469,(R Z4128 u14 14),Z469,Z469⟩,⟨Z1309,(R Z5005 u106 106),Z1309,Z1309⟩,⟨Z2144,Z6254,Z2144,Z2144⟩,⟨(R u124 Z3092 124),Z7344,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4296,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1470 29),(R Z5178 u14 14),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2315 109),Z6694,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3434,(R (R Z7450 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z139,Z3710,(R Z7604 u64 64),Z139⟩,⟨(R Z1010 u24 24),Z4737,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u103 Z1798 103),(R Z5457 u106 106),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2556 113),Z6856,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z308,Z3994,(R Z7767 u64 64),Z308⟩,⟨Z1147,Z4889,Z1147,Z1147⟩,⟨Z1931,Z5966,Z1931,Z1931⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R Z7188 u16 16) u80 80),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z511 u106 106),(R Z4151 u14 14),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1343,(R Z5060 u14 14),Z1343,Z1343⟩,⟨(R Z2210 u47 47),(R (R Z6322 u16 16) u80 80),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u126 Z3202 126),(R (R Z7401 u16 16) u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z722,Z4384,Z722,Z722⟩,⟨(R u29 Z1502 29),Z5222,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2409 109),Z6769,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3505,(R (R Z7466 u16 16) u80 80),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3525,(R (R Z7472 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z767,Z4404,Z767,Z767⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5230,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6779 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z158,Z3722,(R Z7617 u64 64),Z158⟩,⟨Z1020,Z4745,Z1020,Z1020⟩,⟨(R u103 Z1810 103),(R (R Z5474 u102 102) u106 106),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2576 49),Z6866,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z331,Z4011,Z7777,Z331⟩,⟨(R (R Z1169 u24 24) u31 31),(R Z4908 u14 14),(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨Z1945,Z5990,Z1945,Z1945⟩,⟨(R Z2916 u61 61),(R (R Z7193 u16 16) u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4162 u14 14) u106 106),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1349,(R Z5067 u14 14),Z1349,Z1349⟩,⟨Z2219,(R (R Z6338 u16 16) u80 80),Z2219,Z2219⟩,⟨(R u126 (R Z3209 u125 125) 126),(R (R Z7406 u16 16) u80 80),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3574,Z7490,(R u65 Z34 65)⟩,⟨Z900,(R Z4525 u106 106),Z900,Z900⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R Z5278 u102 102) u106 106),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R Z2484 u80 80),Z6795,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z184,Z3763,(R (R Z7651 u24 24) u64 64),Z184⟩,⟨Z1037,Z4773,Z1037,Z1037⟩,⟨Z1831,(R Z5542 u102 102),Z1831,Z1831⟩,⟨(R u113 Z2615 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z357,Z4054,Z357,Z357⟩,⟨Z1196,Z4938,Z1196,Z1196⟩,⟨(R u103 Z2022 103),Z6086,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z7237 u24 24) u64 64),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨(R Z562 u91 91),Z4212,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R (R u27 Z1381 27) u31 31),(R Z5102 u14 14),(R (R u27 Z1381 27) u31 31),(R (R u27 Z1381 27) u31 31)⟩,⟨Z2246,Z6426,Z2246,Z2246⟩,⟨Z3324,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3619,Z7524,(R u65 Z66 65)⟩,⟨Z930,Z4567,Z930,Z930⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5342,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2513 113),(R Z6817 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3830,Z7691,(R u65 Z227 65)⟩,⟨Z1095,(R Z4804 u102 102),Z1095,Z1095⟩,⟨Z1851,Z5611,Z1851,Z1851⟩,⟨(R u113 Z2713 113),Z7017,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4095 u106 106),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1249 u120 120),(R Z4970 u102 102),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u56 Z2049 56),Z6182,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u124 Z3080 124),(R (R Z7301 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z590 u16 16),Z4258,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1451,(R Z5142 u14 14),Z1451,Z1451⟩,⟨Z2286,Z6574,Z2286,Z2286⟩,⟨Z3384,(R (R Z7438 u16 16) u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3656,(R Z7576 u24 24),(R u1 Z104 1)⟩,⟨Z989,(R Z4652 u106 106),Z989,Z989⟩,⟨(R Z1762 u106 106),(R Z5424 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2530 49),Z6839,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z287,Z3884,(R Z7740 u64 64),Z287⟩,⟨Z1133,(R Z4850 u102 102),Z1133,Z1133⟩,⟨Z1867,Z5738,Z1867,Z1867⟩,⟨(R u63 (R u56 Z2792 56) 63),(R (R Z7080 u16 16) u80 80),(R u63 (R u56 Z2792 56) 63),(R u63 (R u56 Z2792 56) 63)⟩⟩,⟨⟨Z488,(R Z4134 u14 14),Z488,Z488⟩,⟨Z1322,Z5015,Z1322,Z1322⟩,⟨Z2157,Z6286,Z2157,Z2157⟩,⟨(R u124 Z3097 124),(R Z7361 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R Z617 u80 80),Z4331,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1485 93),(R Z5199 u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),(R Z6736 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3464,(R (R Z7455 u16 16) u80 80),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3531,(R (R Z7477 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z774 u80 80),(R Z4435 u102 102),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1534 93),(R Z5240 u106 106),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z6783 u16 16) u80 80),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z163,Z3733,(R Z7633 u24 24),Z163⟩,⟨Z1024,(R Z4754 u14 14),Z1024,Z1024⟩,⟨Z1819,(R Z5489 u106 106),Z1819,Z1819⟩,⟨(R u49 Z2586 49),(R Z6873 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u103 Z335 103),(R Z4016 u102 102),Z7798,(R u103 Z335 103)⟩,⟨Z1175,(R (R Z4914 u14 14) u106 106),Z1175,Z1175⟩,⟨Z1949,Z6006,Z1949,Z1949⟩,⟨(R u113 Z2933 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z530,(R Z4167 u14 14),Z530,Z530⟩,⟨Z1355,(R Z5075 u14 14),Z1355,Z1355⟩,⟨Z2230,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2230,Z2230⟩,⟨(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3589,Z7498,(R u1 Z38 1)⟩,⟨Z905,Z4529,Z905,Z905⟩,⟨(R Z1653 u80 80),(R Z5293 u106 106),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2490 49),Z6800,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z188,Z3771,(R Z7662 u24 24),Z188⟩,⟨Z1041,Z4778,Z1041,Z1041⟩,⟨Z1835,(R Z5553 u102 102),Z1835,Z1835⟩,⟨Z2628,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4066,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1200,(R Z4945 u106 106),Z1200,Z1200⟩,⟨(R u103 Z2027 103),(R (R Z6110 u16 16) u80 80),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u126 (R u124 Z2985 124) 126),Z7266,(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩,⟨⟨Z567,(R Z4219 u102 102),Z567,Z567⟩,⟨Z1413,(R (R Z5108 u14 14) u106 106),Z1413,Z1413⟩,⟨Z2253,Z6506,Z2253,Z2253⟩,⟨Z3328,(R (R (R Z7426 u16 16) u24 24) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,Z7546,(R u65 Z70 65)⟩,⟨Z934,(R (R Z4594 u102 102) u106 106),Z934,Z934⟩,⟨Z1729,(R Z5364 u102 102),Z1729,Z1729⟩,⟨(R u113 Z2517 113),(R Z6821 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z247,Z3847,Z7705,Z247⟩,⟨Z1113,Z4815,Z1113,Z1113⟩,⟨Z1855,(R Z5620 u102 102),Z1855,Z1855⟩,⟨Z2734,(R Z7056 u24 24),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z434 65),Z4101,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1253 u120 120),Z4980,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u103 Z2065 103),Z6206,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u124 Z3085 124),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z595,Z4271,Z595,Z595⟩,⟨(R u124 Z1455 124),(R Z5151 u14 14),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2298 45),(R Z6626 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3392,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3671,Z7581,(R u65 Z118 65)⟩,⟨Z997,Z4674,Z997,Z997⟩,⟨(R Z1786 u39 39),Z5433,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2549 113),Z6843,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3975,(R Z7747 u64 64),(R Z296 u102 102)⟩,⟨Z1137,(R Z4859 u102 102),Z1137,Z1137⟩,⟨Z1871,Z5774,Z1871,Z1871⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z7110 u24 24),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z499,(R Z4139 u14 14),Z499,Z499⟩,⟨Z1328,(R Z5024 u102 102),Z1328,Z1328⟩,⟨Z2162,(R (R (R Z6302 u16 16) u24 24) u80 80),Z2162,Z2162⟩,⟨(R u124 Z3101 124),Z7378,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4350,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1490 93),Z5209,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,Z6754,Z2329,Z2329⟩,⟨Z3489,(R (R Z7459 u16 16) u80 80),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3540,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4448,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1582 93),(R Z5259 u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2467,(R (R Z6787 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨Z167,Z3739,(R Z7637 u24 24),Z167⟩,⟨Z1028,(R (R Z4759 u14 14) u102 102),Z1028,Z1028⟩,⟨Z1823,(R Z5512 u102 102),Z1823,Z1823⟩,⟨(R u49 Z2591 49),(R Z6889 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 Z342 103),Z4026,(R Z7816 u64 64),(R u103 Z342 103)⟩,⟨Z1180,Z4923,Z1180,Z1180⟩,⟨(R u103 Z2007 103),(R (R Z6042 u16 16) u80 80),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2946,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z543,(R Z4172 u14 14),Z543,Z543⟩,⟨Z1359,(R Z5088 u14 14),Z1359,Z1359⟩,⟨Z2237,Z6366,Z2237,Z2237⟩,⟨(R u126 Z3306 126),(R (R Z7414 u16 16) u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3595,(R Z7506 u24 24),(R u1 Z42 1)⟩,⟨Z920,Z4534,Z920,Z920⟩,⟨(R Z1658 u80 80),(R Z5318 u102 102),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2505 49),(R Z6806 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z192,Z3793,(R Z7670 u24 24),Z192⟩,⟨(R u29 Z1051 29),Z4789,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1839,Z5572,Z1839,Z1839⟩,⟨(R u124 Z2663 124),(R Z6971 u24 24),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z385,Z4078,Z385,Z385⟩,⟨Z1232,Z4953,Z1232,Z1232⟩,⟨Z2041,Z6130,Z2041,Z2041⟩,⟨(R u63 Z3011 63),(R Z7291 u64 64),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z574,(R Z4228 u106 106),Z574,Z574⟩,⟨(R u27 Z1418 27),(R Z5117 u14 14),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R Z2263 u60 60),Z6537,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3351,(R (R (R Z7430 u16 16) u24 24) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3642,(R Z7556 u64 64),(R u1 Z89 1)⟩,⟨Z968,(R Z4599 u102 102),Z968,Z968⟩,⟨Z1734,Z5376,Z1734,Z1734⟩,⟨Z2522,Z6829,Z2522,Z2522⟩⟩,⟨⟨Z266,Z3861,(R Z7717 u64 64),Z266⟩,⟨(R Z1118 u24 24),Z4820,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1859,(R Z5710 u106 106),Z1859,Z1859⟩,⟨(R u56 Z2747 56),(R (R Z7071 u16 16) u80 80),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4122 u14 14),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1287 93),Z4986,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2122 109),(R (R Z6233 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3089 124),(R Z7336 u24 24),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z605,(R Z4278 u102 102),Z605,Z605⟩,⟨(R u124 Z1459 124),(R (R Z5160 u14 14) u102 102),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R Z6649 u64 64),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3412,(R (R Z7447 u16 16) u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3677,Z7585,(R u65 Z128 65)⟩,⟨Z1004,Z4734,Z1004,Z1004⟩,⟨(R Z1791 u39 39),Z5438,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2553 113),Z6850,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z300,Z3982,(R Z7753 u64 64),Z300⟩,⟨Z1144,(R Z4870 u102 102),Z1144,Z1144⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5954,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u56 Z2852 56),Z7158,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z508 u106 106),(R Z4147 u14 14),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1336,(R Z5057 u14 14),Z1336,Z1336⟩,⟨Z2199,(R (R Z6310 u16 16) u80 80),Z2199,Z2199⟩,⟨(R u126 Z3195 126),(R (R Z7398 u16 16) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z719 u80 80),Z4370,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5215 u106 106),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6759,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3496,(R (R Z7463 u16 16) u80 80),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3566,(R (R Z7486 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4514,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u31 31),(R Z5268 u102 102),(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R (R Z1627 u16 16) u24 24) u31 31)⟩,⟨Z2475,(R (R Z6791 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨Z176,Z3759,(R Z7641 u24 24),Z176⟩,⟨Z1032,Z4768,Z1032,Z1032⟩,⟨Z1827,(R Z5533 u102 102),Z1827,Z1827⟩,⟨(R u113 Z2605 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4032,Z7834,(R u103 Z346 103)⟩,⟨Z1184,(R Z4928 u102 102),Z1184,Z1184⟩,⟨(R u103 Z2011 103),Z6062,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R (R Z2968 u60 60) u62 62),Z7220,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z556,Z4200,Z556,Z556⟩,⟨(R u27 Z1374 27),(R (R Z5093 u14 14) u102 102),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2241,Z6406,Z2241,Z2241⟩,⟨Z3319,(R (R Z7418 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3615,Z7516,(R u65 Z62 65)⟩,⟨Z925,(R Z4556 u102 102),Z925,Z925⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5330,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2509 113),Z6810,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3813,(R (R Z7686 u24 24) u64 64),(R u1 Z200 1)⟩,⟨(R u93 Z1077 93),Z4794,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1847,Z5602,Z1847,Z1847⟩,⟨(R Z2677 u120 120),Z6984,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z392,Z4084,Z392,Z392⟩,⟨Z1239,Z4961,Z1239,Z1239⟩,⟨Z2045,Z6158,Z2045,Z2045⟩,⟨(R u124 Z3028 124),(R (R Z7297 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z581,Z4234,Z581,Z581⟩,⟨Z1425,(R Z5122 u14 14),Z1425,Z1425⟩,⟨(R u124 Z2276 124),Z6546,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3359,(R (R Z7434 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3649,(R Z7571 u24 24),(R u1 Z99 1)⟩,⟨(R Z984 u91 91),(R Z4604 u102 102),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z1754,(R Z5397 u106 106),Z1754,Z1754⟩,⟨(R u49 Z2526 49),Z6833,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z276,Z3880,(R Z7731 u64 64),Z276⟩,⟨Z1124,(R Z4829 u102 102),Z1124,Z1124⟩,⟨Z1863,(R Z5719 u102 102),Z1863,Z1863⟩,⟨(R u126 Z2778 126),(R (R Z7075 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z475,(R Z4130 u14 14),Z475,Z475⟩,⟨Z1316,Z5006,Z1316,Z1316⟩,⟨Z2150,Z6266,Z2150,Z2150⟩,⟨(R u124 Z3093 124),Z7345,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z613 u80 80),Z4314,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1471 29),Z5193,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2317 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3437,(R (R Z7451 u16 16) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z141,Z3712,Z7605,Z141⟩,⟨Z1016,Z4740,Z1016,Z1016⟩,⟨Z1799,Z5458,Z1799,Z1799⟩,⟨(R u113 Z2557 113),Z6857,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3998,Z7769,(R Z323 u39 39)⟩,⟨Z1148,(R Z4904 u14 14),Z1148,Z1148⟩,⟨Z1936,(R (R Z5970 u16 16) u80 80),Z1936,Z1936⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z7189 u16 16) u80 80),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z512,(R Z4152 u14 14),Z512,Z512⟩,⟨Z1344,(R Z5062 u14 14),Z1344,Z1344⟩,⟨(R Z2211 u47 47),(R (R Z6326 u16 16) u80 80),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u126 (R Z3205 u125 125) 126),(R (R Z7402 u16 16) u80 80),(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩,⟨⟨Z724,(R Z4388 u102 102),Z724,Z724⟩,⟨(R u29 Z1505 29),Z5224,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6770,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3506,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3506,Z3506⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34213 ok34213)
