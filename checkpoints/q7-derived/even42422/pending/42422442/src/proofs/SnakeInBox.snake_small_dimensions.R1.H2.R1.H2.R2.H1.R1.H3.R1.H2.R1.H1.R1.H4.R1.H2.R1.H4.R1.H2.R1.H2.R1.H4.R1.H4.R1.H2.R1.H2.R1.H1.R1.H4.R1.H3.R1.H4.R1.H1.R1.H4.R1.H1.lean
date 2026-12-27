import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s34807 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506487) (lf 9076861042636729712710) (lf 57349)) (node (lf 10773348927599370608674) (lf 1144031966183538774) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 57730333745161) (lf 123159530176596) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449944167) (lf 1130538758749208632) (lf 7449944167) (lf 7449944167))) (node (node (lf 9739988966106397196292) (lf 3539291) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1369121227842879504) (lf 7379517363785671557136) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 44535388905489) (lf 8265105211006091182126) (lf 44535388905489) (lf 44535388905489)) (node (lf 13503584176538450182190) (lf 666607517547266056) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 5436219409) (lf 900809545336029200) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651826838) (lf 7896017195049270280216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999917328870719638) (lf 9371954907919625748556) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577650871) (lf 9445669791436188024844) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429905047) (lf 16913031292) (lf 14429905047) (lf 14429905047)) (node (lf 1056831) (lf 7379517370382741323804) (lf 1056831) (lf 1056831)) (node (lf 8523604055) (lf 1130533258775068692) (lf 8523604055) (lf 8523604055)) (node (lf 17249067233) (lf 1153022668266995760) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1335431) (lf 3506497) (lf 1108016358136594520) (lf 1335431)) (node (lf 10847144912192639614982) (lf 8264825971336519286800) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1044949476249731208) (lf 7527082324569524437036) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16577781959) (lf 108857557303323) (lf 16577781959) (lf 16577781959))) (node (node (lf 900803498022609028) (lf 3309929) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 31339638464533) (lf 9298113855443775946768) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916691) (lf 8265060178308352278580) (lf 14295916691) (lf 14295916691)) (node (lf 17248886993) (lf 1044909887320358920) (lf 17248886993) (lf 17248886993))) (node (node (lf 29139004497941) (lf 702645109250031640) (lf 29139004497941) (lf 29139004497941)) (node (lf 516123) (lf 9371864807339775852568) (lf 516123) (lf 516123)) (node (lf 12691760790363645214744) (lf 16845045787) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17248886969) (lf 8781695095570539806740) (lf 17248886969) (lf 17248886969))) (node (node (lf 48929945329673) (lf 963865983540813870) (lf 48929945329673) (lf 48929945329673)) (node (lf 1613893) (lf 9298077833243826683932) (lf 1613893) (lf 1613893)) (node (lf 141302345474257) (lf 1130537656955863062) (lf 141302345474257) (lf 141302345474257)) (node (lf 3211529) (lf 140746079010864) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630683653) (lf 3440973) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 98965710602256) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 9298077842039919706156) (lf 112713566560397) (lf 112713566560397)) (node (lf 109412288176133265261412394) (lf 1153059507275825232) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 112710479093899) (lf 3277175) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702859460773) (lf 9371648634557661675544) (lf 134702859460773) (lf 134702859460773)) (node (lf 102762974726246480931749908) (lf 7896125297933001785398) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 68727329169461) (lf 8560181037701221892104) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117108257235077) (lf 783712101566103580) (lf 117108257235077) (lf 117108257235077)) (node (lf 1126004373065187498) (lf 112160655638556) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 2056415) (lf 1130531058946473992) (lf 2056415) (lf 2056415)) (node (lf 70926889558125) (lf 7305793448880598712356) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 237595) (lf 918844288233209928) (lf 237595) (lf 237595)) (node (lf 8412670172895966150788) (lf 116559775957036) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990885) (lf 137999849750566) (lf 1990885) (lf 1990885)) (node (lf 3227941) (lf 1071957873766629432) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764803079) (lf 3359063) (lf 4764803079) (lf 4764803079)) (node (lf 1062952877763625100) (lf 9297933711458680799248) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7449747527) (lf 9297969756748374245422) (lf 7449747527) (lf 7449747527)) (node (lf 139104127639725) (lf 1108015258960576620) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7527046286980976582788) (lf 3441023) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 93696104730989123407855638) (lf 7822194189957278826520) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106488855) (lf 8265096218100487585864) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826975260727) (lf 9076861008551869251592) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10256777044238889312262) (lf 12080930868) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 16980091053) (lf 6641611578635998052380) (lf 16980091053) (lf 16980091053)) (node (lf 15101305045) (lf 1130531059214909452) (lf 15101305045) (lf 15101305045)) (node (lf 140204310388959) (lf 1071946878650351652) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 237585) (lf 1144026463994478659) (lf 237585) (lf 237585)) (node (lf 40136939708425) (lf 138550545711156) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693637) (lf 16845045808) (lf 7315693637) (lf 7315693637)) (node (lf 3457327) (lf 1098986069003272260) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 90119) (lf 3277113) (lf 1044949469739286608) (lf 90119)) (node (lf 125906229502117) (lf 1144037463741677664) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107132035271) (lf 139652339056726) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927751) (lf 1130512371275055172) (lf 7449927751) (lf 7449927751))) (node (node (lf 9740205143287027277830) (lf 3440993) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12282405043) (lf 9297978747454954586128) (lf 12282405043) (lf 12282405043)) (node (lf 114912724066449) (lf 9371954891426951331886) (lf 114912724066449) (lf 114912724066449)) (node (lf 16040911023) (lf 6789077433839769534472) (lf 16040911023) (lf 16040911023))) (node (node (lf 114908697043081) (lf 918841536031588368) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339772813337) (lf 7527091320773662916632) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287348821) (lf 9371909876321398472788) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310323383) (lf 9445795892225754628108) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 13745439023113) (lf 810742501865848876) (lf 13745439023113) (lf 13745439023113)) (node (lf 1056825) (lf 8264961085922410414108) (lf 1056825) (lf 1056825)) (node (lf 1843423) (lf 1153059503249293332) (lf 1843423) (lf 1843423)) (node (lf 17249050849) (lf 1044942872669356080) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1597579) (lf 3195205) (lf 9076861061328427384936) (lf 1597579)) (node (lf 1035927981061849222) (lf 6346382602065745772560) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758980235) (lf 9297969755648862617644) (lf 13758980235) (lf 13758980235)) (node (lf 1621353597059760200) (lf 1130533262130511942) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1400971) (lf 3195245) (lf 1400971) (lf 1400971)) (node (lf 93089501971846011145191444) (lf 9372080975723843518480) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1744981) (lf 9298113875234985246772) (lf 1744981) (lf 1744981)) (node (lf 140753462165712) (lf 9445561702846107680776) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 83417800140907063963435012) (lf 783709902542848024) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1007659) (lf 9371900836136794882072) (lf 1007659) (lf 1007659)) (node (lf 1007709) (lf 1130480481410842632) (lf 1007709) (lf 1007709)) (node (lf 135256306679992) (lf 9445471638550141501462) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 5973155865) (lf 1144009971319988270) (lf 5973155865) (lf 5973155865)) (node (lf 97926681115943860034904130) (lf 9298113862040845713436) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1153045214564942032) (lf 137999715532836) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3195149) (lf 7305793459875714990136) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074084997) (lf 3359055) (lf 11074084997) (lf 11074084997)) (node (lf 59926403915789) (lf 116557896908816) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724033677) (lf 9298113870836938735660) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943819) (lf 138005084799064) (lf 16040943819) (lf 16040943819))) (node (node (lf 95118293082253) (lf 3187075) (lf 95118293082253) (lf 95118293082253)) (node (lf 9002857885867424759956) (lf 100065759117336) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330671253) (lf 7896161326730020814902) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980549875) (lf 9076689871766028861448) (lf 16980549875) (lf 16980549875))) (node (node (lf 117110136348821) (lf 900827138327379996) (lf 117110136348821) (lf 117110136348821)) (node (lf 499741) (lf 138548935098396) (lf 499741) (lf 499741)) (node (lf 1126021967398977738) (lf 1130538755527983112) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 114852565098911132447113276) (lf 7674737337554715590692) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 103914386137229) (lf 963880284506996808) (lf 103914386137229) (lf 103914386137229)) (node (lf 127008023060679) (lf 109962840309806) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990887) (lf 1130517866820010022) (lf 1990887) (lf 1990887)) (node (lf 3211559) (lf 9445804923614265196600) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1122439) (lf 3490135) (lf 1122439) (lf 1122439)) (node (lf 61026049810471) (lf 7379481334988652527632) (lf 61026049810471) (lf 61026049810471)) (node (lf 1504253957957566534) (lf 7896026214343152943150) (lf 1504253957957566534) (lf 1504253957957566534)) (node (lf 15906676909) (lf 1130538762373087342) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433739) (lf 1597475) (lf 1433739) (lf 1433739)) (node (lf 105015777091751) (lf 9371720692151699734552) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151174) (lf 9298122893429356281928) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13798732086116386390102) (lf 7674584201973245181964) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 118207768879251) (lf 13422362691) (lf 118207768879251) (lf 118207768879251)) (node (lf 516151) (lf 7822203199355556839452) (lf 516151) (lf 516151)) (node (lf 14832804045) (lf 1130538755796418572) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099733975230) (lf 882796792335859750) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 6509764625) (lf 1008922871206674499) (lf 6509764625) (lf 6509764625)) (node (lf 57730333745223) (lf 117659958689846) (lf 57730333745223) (lf 57730333745223)) (node (lf 6778560549) (lf 138005084799024) (lf 6778560549) (lf 6778560549)) (node (lf 3211569) (lf 9076861041537218084932) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440955) (lf 1107999865461997648) (lf 77978150488493595035746308)) (node (lf 1026919682631049378) (lf 83572547584016) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 114912455598217) (lf 6641611587432091074604) (lf 114912455598217) (lf 114912455598217)) (node (lf 6912794663) (lf 1130531062973005892) (lf 6912794663) (lf 6912794663))) (node (node (lf 84122371432581) (lf 3539297) (lf 84122371432581) (lf 84122371432581)) (node (lf 16308953267) (lf 8265042144118633463824) (lf 16308953267) (lf 16308953267)) (node (lf 15101206729) (lf 9371765743541136310324) (lf 15101206729) (lf 15101206729)) (node (lf 17248936173) (lf 7674584199774221926408) (lf 17248936173) (lf 17248936173))) (node (node (lf 10134659219) (lf 963877532305375248) (lf 10134659219) (lf 10134659219)) (node (lf 101717107974297) (lf 9297978751853001097240) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287348761) (lf 9298167937122211463254) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577896681) (lf 828743699055116308) (lf 16577896681) (lf 16577896681))) (node (node (lf 3825410071) (lf 918841537910636588) (lf 3825410071) (lf 3825410071)) (node (lf 565315) (lf 7822320292945868685340) (lf 565315) (lf 565315)) (node (lf 1843297) (lf 1130504671606538262) (lf 1843297) (lf 1843297)) (node (lf 3219847) (lf 936857579513495600) (lf 3219847) (lf 3219847)))) (node (node (node (lf 872488965) (lf 3342661) (lf 9445840980998586548332) (lf 872488965)) (node (lf 7181017131) (lf 7379400270195359711248) (lf 7181017131) (lf 7181017131)) (node (lf 44535388872717) (lf 7896026213243641315372) (lf 44535388872717) (lf 44535388872717)) (node (lf 197919140266056) (lf 1153030364848504859) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 42333143965709) (lf 3342701) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702591025331) (lf 6641530511643681980440) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327403610181) (lf 9298167918430513791028) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577896691) (lf 8560172030501967134728) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516071190675) (lf 918817891968114712) (lf 99516071190675) (lf 99516071190675)) (node (lf 1548459) (lf 9298167903037351002136) (lf 1548459) (lf 1548459)) (node (lf 614427) (lf 1130494775062216712) (lf 614427) (lf 614427)) (node (lf 1024123) (lf 9076861016248450646038) (lf 1024123) (lf 1024123))) (node (node (lf 101715094462601) (lf 1008905279020490804) (lf 101715094462601) (lf 101715094462601)) (node (lf 117111747322053) (lf 9371909845535072895004) (lf 117111747322053) (lf 117111747322053)) (node (lf 942181) (lf 1130517866685792292) (lf 942181) (lf 942181)) (node (lf 3326231) (lf 9445615772429915291704) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221601413) (lf 3539279) (lf 13221601413) (lf 13221601413)) (node (lf 95119232770189) (lf 139647641436176) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132676) (lf 9298167914032467279916) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792478797) (lf 1130533264412213352) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 112710479093893) (lf 3416479) (lf 112710479093893) (lf 112710479093893)) (node (lf 1499191) (lf 117657945423896) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364884) (lf 8265105215404137693238) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980549813) (lf 9445669789237164769288) (lf 16980549813) (lf 16980549813))) (node (node (lf 7822230218758660702340) (lf 1008892084880957468) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8389107765) (lf 6715389547731715719196) (lf 8389107765) (lf 8389107765)) (node (lf 8389402717) (lf 1130493675819008012) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513899808129212) (lf 936838888352776228) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 120956816359564) (lf 1144024269602144328) (lf 120956816359564) (lf 120956816359564)) (node (lf 963880284776317062) (lf 123156980039726) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1597603) (lf 1130534359494672422) (lf 1597603) (lf 1597603)) (node (lf 3375405) (lf 8560181070686570725444) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1237127) (lf 3227993) (lf 1237127) (lf 1237127)) (node (lf 16040452267) (lf 9297942718657935556624) (lf 16040452267) (lf 16040452267)) (node (lf 1712209) (lf 8265042160611307880494) (lf 1712209) (lf 1712209)) (node (lf 139104127590605) (lf 1153059509691744372) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1140957193) (lf 878287698908119056) (lf 1140957193) (lf 1140957193)) (node (lf 100617327796375) (lf 7527055291976643887128) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038389123694614) (lf 9372081006510169096264) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17114783987) (lf 7674728317161321299980) (lf 17114783987) (lf 17114783987))) (node (node (lf 100615582834823) (lf 14227767331) (lf 100615582834823) (lf 100615582834823)) (node (lf 8523341879) (lf 9371729701549977747484) (lf 8523341879) (lf 8523341879)) (node (lf 14832738461) (lf 1130494775867523092) (lf 14832738461) (lf 14832738461)) (node (lf 70927023841377) (lf 9445669805729839185958) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 319523) (lf 1144030862041055299) (lf 319523) (lf 319523)) (node (lf 57729796874309) (lf 117661166649416) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443613413) (lf 1130511270958104632) (lf 16443613413) (lf 16443613413)) (node (lf 3424565) (lf 9445669823322025230406) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 9445831958406169002064) (lf 1335429)) (node (lf 1368103) (lf 6715299469142098378768) (lf 1368103) (lf 1368103)) (node (lf 936859236700815496) (lf 7895990184446622285868) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15638257831) (lf 1130538759554515012) (lf 15638257831) (lf 15638257831))) (node (node (lf 7379382255801213173892) (lf 3178857) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31339638579221) (lf 8265060158517142978576) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728595) (lf 9298059832039456702516) (lf 1728595) (lf 1728595)) (node (lf 17248936145) (lf 828737101985349640) (lf 17248936145) (lf 17248936145))) (node (node (lf 14161207443) (lf 1135014318145765392) (lf 14161207443) (lf 14161207443)) (node (lf 101717040857240) (lf 9371846792941266337816) (lf 101717040857240) (lf 101717040857240)) (node (lf 48933972287513) (lf 137997836312584) (lf 48933972287513) (lf 48933972287513)) (node (lf 16577798329) (lf 8560181044298291658772) (lf 16577798329) (lf 16577798329))) (node (node (lf 48932092846103) (lf 1135001675037114412) (lf 48932092846103) (lf 48932092846103)) (node (lf 1614019) (lf 9371846795140289593372) (lf 1614019) (lf 1614019)) (node (lf 8657838169) (lf 137998776336406) (lf 8657838169) (lf 8657838169)) (node (lf 3482023) (lf 114355115524144) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409392645) (lf 3293511) (lf 1409392645) (lf 1409392645)) (node (lf 15772000427) (lf 9297861653864642740240) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947084) (lf 7527172396562072010796) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257865) (lf 1130533262801600592) (lf 15638257865) (lf 15638257865))) (node (node (lf 86321394720907) (lf 3195253) (lf 86321394720907) (lf 86321394720907)) (node (lf 101716973625493) (lf 7822122132363240767512) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135043605) (lf 7896107283534492270646) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 9076680864566774104072) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86321931657349) (lf 1134990677303123992) (lf 86321931657349) (lf 86321931657349)) (node (lf 2056383) (lf 95667980976156) (lf 2056383) (lf 2056383)) (node (lf 1810635) (lf 1130512367248523272) (lf 1810635) (lf 1810635)) (node (lf 2089211) (lf 90165859450916) (lf 2089211) (lf 2089211))) (node (node (lf 101165338640532) (lf 954870335600754742) (lf 101165338640532) (lf 101165338640532)) (node (lf 8412670172896167502018) (lf 95669054717996) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942187) (lf 1130534359360454692) (lf 942187) (lf 942187)) (node (lf 3490077) (lf 9445624779629170049080) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7231862348606289805445) (lf 3424597) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1062952877763674276) (lf 7379472327789397770256) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854107422429315212) (lf 7527082325669036064814) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13429720636300764741676) (lf 1153059508886437992) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7526974222789667537028) (lf 3539325) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 65424633258023) (lf 6420241640352802766872) (lf 65424633258023) (lf 65424633258023)) (node (lf 1761367) (lf 9371954895824997842998) (lf 1761367) (lf 1761367)) (node (lf 139104664330421) (lf 1098953083654438920) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 47832447000599) (lf 13087637548) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058221) (lf 7895981168451274506268) (lf 12685058221) (lf 12685058221)) (node (lf 6241820701) (lf 1130511268005314572) (lf 6241820701) (lf 6241820701)) (node (lf 115457138711704186634616894) (lf 9002947946860493013028) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1564823) (lf 963882483530252364) (lf 1564823) (lf 1564823)) (node (lf 1646665) (lf 109963242962996) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 138001057775664) (lf 7852597349) (lf 7852597349)) (node (lf 3522861) (lf 9445669822222513602628) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13355901063) (lf 3391835) (lf 13355901063) (lf 13355901063)) (node (lf 3288719405) (lf 7822230214356251344912) (lf 3288719405) (lf 3288719405)) (node (lf 6510223433) (lf 9298077843139431333934) (lf 6510223433) (lf 6510223433)) (node (lf 1957999) (lf 9445363544462503018504) (lf 1957999) (lf 1957999))) (node (node (lf 44533509398541) (lf 783705504496336912) (lf 44533509398541) (lf 44533509398541)) (node (lf 7010591510958326464662) (lf 9297942723055982067736) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068487) (lf 9371900864724097204300) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114783959) (lf 891789697939456012) (lf 17114783959) (lf 17114783959))) (node (node (lf 14429642899) (lf 14362894422) (lf 14429642899) (lf 14429642899)) (node (lf 17114325175) (lf 7896017197248293535772) (lf 17114325175) (lf 17114325175)) (node (lf 6510338135) (lf 1130512368053829652) (lf 6510338135) (lf 6510338135)) (node (lf 17249067261) (lf 891813885987192880) (lf 17249067261) (lf 17249067261))) (node (node (lf 1368227) (lf 1008923977362178134) (lf 1368227) (lf 1368227)) (node (lf 57729259970569) (lf 116561923440716) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 1130531062167699512) (lf 16443547813) (lf 16443547813)) (node (lf 3359031) (lf 1098987168514900038) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155653) (lf 3522871) (lf 9445795924111591833670) (lf 155653)) (node (lf 10773348923200854310916) (lf 1135030259721961539) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114912455614661) (lf 138552693194836) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986815079) (lf 1153059505665212472) (lf 7986815079) (lf 7986815079))) (node (node (lf 79791760533807327459983364) (lf 3318163) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1466419) (lf 7527091316375616405520) (lf 1466419) (lf 1466419)) (node (lf 53331750395921) (lf 9298122879135705120814) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718443) (lf 8559955857719852957704) (lf 17114718443) (lf 17114718443))) (node (node (lf 9731940489) (lf 900799095143686160) (lf 9731940489) (lf 9731940489)) (node (lf 9076653868811560468630) (lf 8264952076524132401176) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951382) (lf 9372081008709192351820) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204310421719) (lf 1044912086343942156) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 7896026202252887867526) (lf 17046986878) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 499761) (lf 7527091322972686172188) (lf 499761) (lf 499761)) (node (lf 1040479) (lf 1130534358286712852) (lf 1040479) (lf 1040479)) (node (lf 17249067233) (lf 891820483057057840) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1597575) (lf 3522881) (lf 1153052355081388120) (lf 1597575)) (node (lf 100617059360903) (lf 9297843639466133225488) (lf 100617059360903) (lf 100617059360903)) (node (lf 630859) (lf 7822230229749414133804) (lf 630859) (lf 630859)) (node (lf 16577781927) (lf 108859906261062) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155211) (lf 3342697) (lf 1155211) (lf 1155211)) (node (lf 64325255864357) (lf 9371900831738748370960) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309215443) (lf 9298077846437966217268) (lf 16309215443) (lf 16309215443)) (node (lf 140753462198504) (lf 1152996279987863560) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 46731190542357) (lf 878287699444989976) (lf 46731190542357) (lf 46731190542357)) (node (lf 417835) (lf 7896161310237346398232) (lf 417835) (lf 417835)) (node (lf 12691792317210438467608) (lf 138004682096667) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 140753999134952) (lf 9076861015148939018260) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 48932092846101) (lf 963877534318641198) (lf 48932092846101) (lf 48932092846101)) (node (lf 46734412161093) (lf 9371864809538799108124) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214564942032) (lf 1153003976569085974) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3260681) (lf 1153049056546455600) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630814725) (lf 3457357) (lf 4630814725) (lf 4630814725)) (node (lf 26941055082509) (lf 100065222246416) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871693) (lf 9371864818334892130348) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040960235) (lf 138004279394392) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321394720901) (lf 3309943) (lf 86321394720901) (lf 86321394720901)) (node (lf 134702322458773) (lf 94568200896536) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470319301) (lf 8265060179407863906358) (lf 134704470319301) (lf 134704470319301)) (node (lf 13724936101522781798484) (lf 8707754990291166740488) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 117110136316053) (lf 810737553593761820) (lf 117110136316053) (lf 117110136316053)) (node (lf 1548349) (lf 116558702215196) (lf 1548349) (lf 1548349)) (node (lf 1728715) (lf 1130533257969762312) (lf 1728715) (lf 1728715)) (node (lf 114852675792889672658419772) (lf 7674728330355460833316) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1286173) (lf 954873083104755784) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 117659287601196) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 1130504672680280102) (lf 1876163) (lf 1876163)) (node (lf 3309861) (lf 1153022668267257912) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617434119) (lf 3408215) (lf 2617434119) (lf 2617434119)) (node (lf 1433647) (lf 9371720687753653223440) (lf 1433647) (lf 1433647)) (node (lf 7449698375) (lf 9371756733043346669614) (lf 7449698375) (lf 7449698375)) (node (lf 130307900154029) (lf 1130538762238869612) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1187979) (lf 3473791) (lf 1187979) (lf 1187979)) (node (lf 93696104703966975552176150) (lf 7895981166252251250712) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426915254295) (lf 9298113886230101524552) (lf 65426915254295) (lf 65426915254295)) (node (lf 65428660084791) (lf 9445795890026731372552) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 10256777044238822162438) (lf 12215148598) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16980091037) (lf 6715398554930970476572) (lf 16980091037) (lf 16980091037)) (node (lf 15101305037) (lf 1130533258238197772) (lf 15101305037) (lf 15101305037)) (node (lf 140204310388927) (lf 1153011673150980132) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6509797393) (lf 1144026468625399884) (lf 6509797393) (lf 6509797393)) (node (lf 48933703852103) (lf 139650057355316) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693605) (lf 138004279394352) (lf 7315693605) (lf 7315693605)) (node (lf 3506479) (lf 1107993268392230980) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 155655) (lf 3309881) (lf 1062963868517204048) (lf 155655)) (node (lf 125905692565637) (lf 1144052852273938499) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912455614601) (lf 138553498501216) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927719) (lf 1130517868833275972) (lf 7449927719) (lf 7449927719))) (node (node (lf 9740205143287027277828) (lf 3473761) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 12148170899) (lf 9371765723749927010320) (lf 12148170899) (lf 12148170899)) (node (lf 15101206733) (lf 9372080992216517935150) (lf 15101206733) (lf 15101206733)) (node (lf 17114718383) (lf 675614716802023432) (lf 17114718383) (lf 17114718383))) (node (node (lf 114358941221000) (lf 954842291477438480) (lf 114358941221000) (lf 114358941221000)) (node (lf 3825655833) (lf 7822239225953552613400) (lf 3825655833) (lf 3825655833)) (node (lf 48934106603593) (lf 9298167936022699835476) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204310192311) (lf 6789077440436839301140) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 31337759301653) (lf 810742495423397932) (lf 31337759301653) (lf 31337759301653)) (node (lf 1056817) (lf 9297978754052024352796) (lf 1056817) (lf 1056817)) (node (lf 17114587351) (lf 1130493676490096662) (lf 17114587351) (lf 17114587351)) (node (lf 2105569) (lf 1071964470836232240) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1597587) (lf 3227973) (lf 9076870070726705397868) (lf 1597587)) (node (lf 8486322024707295297670) (lf 6420169578360718196752) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053954476615417994) (lf 9371756731943835041836) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 197919140266084) (lf 1130534361642156102) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 1663115) (lf 3244397) (lf 1663115) (lf 1663115)) (node (lf 93091568025198314593337380) (lf 85772107743256) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 46734814781461) (lf 9371900851529957670964) (lf 46734814781461) (lf 46734814781461)) (node (lf 140753327947984) (lf 7305793433487435923464) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 83418980732527781374738436) (lf 810731500307120152) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 94905178124558540946620442) (lf 8265105198911463276568) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761883) (lf 1130484879457419272) (lf 761883) (lf 761883)) (node (lf 140753999036600) (lf 9445561710542689075222) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 48932092846089) (lf 900818886352863267) (lf 48932092846089) (lf 48932092846089)) (node (lf 97926681079912863791333380) (lf 9371900838335818137628) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140752589668560) (lf 1130504672546062372) (lf 140752589668560) (lf 140752589668560)) (node (lf 3195157) (lf 7674728341350577111096) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221568645) (lf 3408207) (lf 13221568645) (lf 13221568645)) (node (lf 90671650296583557193433100) (lf 117657408552976) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130306960629957) (lf 9371900847131911159852) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943787) (lf 135247849783323) (lf 16040943787) (lf 16040943787))) (node (node (lf 112710479126669) (lf 3219847) (lf 112710479126669) (lf 112710479126669)) (node (lf 9002839869819446395028) (lf 109961363914776) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470204565) (lf 8265096208204882935862) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662517) (lf 9445624753240890982408) (lf 16443662517) (lf 16443662517))) (node (node (lf 6641530511650192507012) (lf 918820090991370268) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1024061) (lf 139648446742556) (lf 1024061) (lf 1024061)) (node (lf 1810525) (lf 1153059502443986952) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131228) (lf 891802892078989348) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121506572181645) (lf 1008916274136809539) (lf 121506572181645) (lf 121506572181645)) (node (lf 118210990497927) (lf 112161863598126) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892547) (lf 137999850078246) (lf 1892547) (lf 1892547)) (node (lf 3260711) (lf 9445831945212029468728) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10134560903) (lf 3539287) (lf 10134560903) (lf 10134560903)) (node (lf 11142328850567662002218) (lf 7527055287578597376016) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 1504262754990161994) (lf 8264961095818015064110) (lf 1504262754990161994) (lf 1504262754990161994)) (node (lf 16980484301) (lf 1153059509289091182) (lf 16980484301) (lf 16980484301))) (node (node (lf 1433735) (lf 684626312694005776) (lf 1433735) (lf 1433735)) (node (lf 101717107859607) (lf 6641611576436974796824) (lf 101717107859607) (lf 101717107859607)) (node (lf 103366625961301253300994070) (lf 9371909869724328706120) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13798732086116386258998) (lf 76971719917580) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 10268893319) (lf 13423370312) (lf 10268893319) (lf 10268893319)) (node (lf 516143) (lf 7895990175650529263644) (lf 516143) (lf 516143)) (node (lf 16980353237) (lf 1153059502712422412) (lf 16980353237) (lf 16980353237)) (node (lf 9445881521099197104318) (lf 891803991590617126) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 794649) (lf 1008922877850550356) (lf 794649) (lf 794649)) (node (lf 48933166964745) (lf 123157516910646) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906709733) (lf 138005219033136) (lf 15906709733) (lf 15906709733)) (node (lf 3244337) (lf 9445795923012080205892) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1106053) (lf 3473723) (lf 1153035862406791248) (lf 1106053)) (node (lf 1026915284114751620) (lf 6346364587667236257808) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595131529) (lf 6715398563727063498796) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040927463) (lf 1130533261996294212) (lf 16040927463) (lf 16040927463))) (node (node (lf 110510650499205) (lf 3162467) (lf 110510650499205) (lf 110510650499205)) (node (lf 8929043885775664726162) (lf 9298059812248247402512) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027399313) (lf 7822320306140008218676) (lf 14027399313) (lf 14027399313)) (node (lf 16040960209) (lf 738665111585325064) (lf 16040960209) (lf 16040960209))) (node (node (lf 12013707411) (lf 1008885487811190800) (lf 12013707411) (lf 12013707411)) (node (lf 12416639157) (lf 9371765728147973521432) (lf 12416639157) (lf 12416639157)) (node (lf 48934106505241) (lf 9371954913417183887446) (lf 48934106505241) (lf 48934106505241)) (node (lf 16577896633) (lf 9445561709443177447444) (lf 16577896633) (lf 16577896633))) (node (node (lf 5972893719) (lf 954857684640227372) (lf 5972893719) (lf 5972893719)) (node (lf 581699) (lf 7896107269240841109532) (lf 581699) (lf 581699)) (node (lf 6510338137) (lf 1130511268676403222) (lf 6510338137) (lf 6510338137)) (node (lf 3285391) (lf 108857557303344) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409359877) (lf 3162439) (lf 1409359877) (lf 1409359877)) (node (lf 7181033515) (lf 7526974222785304559632) (lf 7181033515) (lf 7181033515)) (node (lf 59928551661581) (lf 8264961094718503436332) (lf 59928551661581) (lf 59928551661581)) (node (lf 197919140249672) (lf 1153059506604736582) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 42334217707533) (lf 3162479) (lf 42334217707533) (lf 42334217707533)) (node (lf 99517816152213) (lf 6715317487938654404632) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972254741) (lf 9371954894725486215220) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662547) (lf 8707745983091911983112) (lf 16443662547) (lf 16443662547))) (node (node (lf 117108257235091) (lf 954846689523949592) (lf 117108257235091) (lf 117108257235091)) (node (lf 2056381) (lf 9371954879332323426328) (lf 2056381) (lf 2056381)) (node (lf 104576584825608356753915930) (lf 137997836484616) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1040507) (lf 9445831926520331796502) (lf 1040507) (lf 1040507))) (node (node (lf 101715094446217) (lf 1144013269854871604) (lf 101715094446217) (lf 101715094446217)) (node (lf 117111478853765) (lf 9298167905236374257692) (lf 117111478853765) (lf 117111478853765)) (node (lf 827459) (lf 137999715860516) (lf 827459) (lf 827459)) (node (lf 3375389) (lf 7674737348549831868472) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074183301) (lf 3244369) (lf 11074183301) (lf 11074183301)) (node (lf 130303739125901) (lf 6420241635954756255760) (lf 130303739125901) (lf 130303739125901)) (node (lf 8117504253868195217548) (lf 9371954890327439704108) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792478765) (lf 1130534363923857512) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 112711552835717) (lf 3441021) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339772698647) (lf 123155503644696) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098995421161226388) (lf 9298122883533751631926) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443547861) (lf 1044909887320686600) (lf 16443547861) (lf 16443547861))) (node (node (lf 7822230220957683957892) (lf 1134992876326379548) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094009373) (lf 7379472334386467536924) (lf 4094009373) (lf 4094009373)) (node (lf 6510321693) (lf 1130494775330652172) (lf 6510321693) (lf 6510321693)) (node (lf 9335178535360133824700) (lf 8560226089090658467876) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 120958896808084) (lf 954875276826345539) (lf 120958896808084) (lf 120958896808084)) (node (lf 1035937878814244998) (lf 138550143057966) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8929278100447367282850) (lf 1130537658029604902) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391789) (lf 9445624786226239815748) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1368199) (lf 3277145) (lf 1368199) (lf 1368199)) (node (lf 16040452263) (lf 9371729694952907980816) (lf 16040452263) (lf 16040452263)) (node (lf 5436448841) (lf 9298059828740921819182) (lf 5436448841) (lf 5436448841)) (node (lf 139104127590573) (lf 1153059509825962102) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 26939175837705) (lf 10939924496) (lf 26939175837705) (lf 26939175837705)) (node (lf 135801968418967) (lf 7822203197156533583896) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116164807) (lf 7896161338824648720460) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880279) (lf 882782498684698636) (lf 16577880279) (lf 16577880279))) (node (node (lf 118207768879239) (lf 14228414548) (lf 118207768879239) (lf 118207768879239)) (node (lf 8523341871) (lf 7379508363183486566428) (lf 8523341871) (lf 8523341871)) (node (lf 16980353181) (lf 137998641790996) (lf 16980353181) (lf 16980353181)) (node (lf 8658083965) (lf 1153012772662607910) (lf 8658083965) (lf 8658083965))) (node (node (lf 352291) (lf 1144030866671910996) (lf 352291) (lf 352291)) (node (lf 44535120437257) (lf 123158724870216) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 1130512370469748792) (lf 15906676933) (lf 15906676933)) (node (lf 3473717) (lf 1044943972181147718) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1597573) (lf 3375425) (lf 1062977062656868440) (lf 1597573)) (node (lf 56628540203047) (lf 7379382255796850196496) (lf 56628540203047) (lf 56628540203047)) (node (lf 8560226109437932765320) (lf 8264925065921484406828) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577847527) (lf 1153029265336860699) (lf 16577847527) (lf 16577847527))) (node (node (lf 900799099506311300) (lf 3211625) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64325255864371) (lf 9298077826646756917264) (lf 64325255864371) (lf 64325255864371)) (node (lf 5839167571) (lf 9371846808334429126708) (lf 5839167571) (lf 5839167571)) (node (lf 17248919785) (lf 882780298319101960) (lf 17248919785) (lf 17248919785))) (node (node (lf 945853788350218387) (lf 1144003925214478352) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 499739) (lf 7822338305145354944536) (lf 499739) (lf 499739)) (node (lf 53332287234073) (lf 137998775836694) (lf 53332287234073) (lf 53332287234073)) (node (lf 17248985321) (lf 9445669795834234535956) (lf 17248985321) (lf 17248985321))) (node (node (lf 1677893641) (lf 1144008871808360492) (lf 1677893641) (lf 1677893641)) (node (lf 1630403) (lf 7822338307344378200092) (lf 1630403) (lf 1630403)) (node (lf 8657838161) (lf 1130531059885998102) (lf 8657838161) (lf 8657838161)) (node (lf 3514795) (lf 1153035862406725680) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483134469) (lf 3342663) (lf 2483134469) (lf 2483134469)) (node (lf 11745452171) (lf 9371648630159615164432) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939107644646129676) (lf 9298059827641410191404) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1908965) (lf 1130534362313244752) (lf 1908965) (lf 1908965))) (node (node (lf 95117487743115) (lf 3277173) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702591025317) (lf 7895909108658213191704) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400632900) (lf 8265042165009354391606) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007157) (lf 9445615746041636225032) (lf 2007157) (lf 2007157))) (node (node (lf 99516339658901) (lf 1143997876692082712) (lf 99516339658901) (lf 99516339658901)) (node (lf 1466539) (lf 98966515908636) (lf 1466539) (lf 1466539)) (node (lf 2056413) (lf 1130517864806744072) (lf 2056413) (lf 2056413)) (node (lf 2056435) (lf 1153011673150652452) (lf 2056435) (lf 2056435))) (node (node (lf 828746454143238280) (lf 1008906378532118582) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 7822338331541218279556) (lf 98967589650476) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 106994141370981130044981282) (lf 1130537657895387172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522845) (lf 936849883469054008) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1105927) (lf 3473749) (lf 1105927) (lf 1105927)) (node (lf 1062944631225090188) (lf 7527046280379342618640) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898083468) (lf 7822230230848925761582) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980484331) (lf 1130534364192292972) (lf 16980484331) (lf 16980484331))) (node (node (lf 7527046280383705464964) (lf 3359103) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 65425170161703) (lf 6641602569237720039448) (lf 65425170161703) (lf 65425170161703)) (node (lf 48934106587207) (lf 9372080996614564446262) (lf 48934106587207) (lf 48934106587207)) (node (lf 9298262528114529304756) (lf 1107960283043397640) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10256632912558071889926) (lf 11678277678) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12685058205) (lf 8264916049926136627228) (lf 12685058205) (lf 12685058205)) (node (lf 8389369933) (lf 1130512367516958732) (lf 8389369933) (lf 8389369933)) (node (lf 115457138711704186097745982) (lf 9076734923155465437220) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1826967) (lf 1008918473160097859) (lf 1826967) (lf 1826967)) (node (lf 44535120453701) (lf 112162266251316) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258181) (lf 138001863180336) (lf 7047258181) (lf 7047258181)) (node (lf 3359023) (lf 1044942872669519940) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13356032135) (lf 3440987) (lf 13356032135) (lf 13356032135)) (node (lf 26941189365777) (lf 8264952072126085890064) (lf 26941189365777) (lf 26941189365777)) (node (lf 5436416017) (lf 7896161322331974303790) (lf 5436416017) (lf 5436416017)) (node (lf 8523735147) (lf 5534689829625983565832) (lf 8523735147) (lf 8523735147))) (node (node (lf 3288473609) (lf 810727102260609040) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651925158) (lf 9371729699350954491928) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976533143) (lf 8265105227498765598796) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114783927) (lf 8560181039900245147660) (lf 17114783927) (lf 17114783927))) (node (node (lf 118209782145171) (lf 15033720928) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564847) (lf 8264952078723155656732) (lf 1564847) (lf 1564847)) (node (lf 794719) (lf 1130517865612050452) (lf 794719) (lf 794719)) (node (lf 17249067261) (lf 101160975794224) (lf 17249067261) (lf 17249067261))) (node (node (lf 1400995) (lf 1135024762163740739) (lf 1400995) (lf 1400995)) (node (lf 57730333810761) (lf 123158993305676) (lf 57730333810761) (lf 57730333810761)) (node (lf 15369543845) (lf 1130533261190987832) (lf 15369543845) (lf 15369543845)) (node (lf 3408183) (lf 1153030364848652358) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 286725) (lf 3178809) (lf 9445804931310846591046) (lf 286725)) (node (lf 10773348927598900822020) (lf 1135030264486920288) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 128106595147973) (lf 139652204838996) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274567) (lf 891820483057057819) (lf 7047274567) (lf 7047274567))) (node (node (lf 9740205138888510980100) (lf 3375457) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3691421747) (lf 7822239221555506102288) (lf 3691421747) (lf 3691421747)) (node (lf 12396644407632368042000) (lf 9371909855430677545006) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16040943791) (lf 8781316786604770230280) (lf 16040943791) (lf 16040943791))) (node (node (lf 14026940557) (lf 900827137522073616) (lf 14026940557) (lf 14026940557)) (node (lf 1515577) (lf 9371756720948718764056) (lf 1515577) (lf 1515577)) (node (lf 1108003719927611542) (lf 8265105231896812109908) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140204310421687) (lf 1152998479011446796) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1253401) (lf 17047249022) (lf 1253401) (lf 1253401)) (node (lf 466993) (lf 7822239228152575868956) (lf 466993) (lf 466993)) (node (lf 15101321431) (lf 1130537656821645332) (lf 15101321431) (lf 15101321431)) (node (lf 2105597) (lf 936856480001851440) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1204363) (lf 3547567) (lf 1153055653616320600) (lf 1204363)) (node (lf 819750800901554310) (lf 9371630615761105649680) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 614411) (lf 7896017206044386557996) (lf 614411) (lf 614411)) (node (lf 15503777959) (lf 138001997561926) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476770955) (lf 3457387) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864341) (lf 9298167898639304491024) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134419) (lf 9371864822732938641460) (lf 14430134419) (lf 14430134419)) (node (lf 130857723298000) (lf 7231952413996934955016) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 46732801155093) (lf 10939990040) (lf 46732801155093) (lf 46732801155093)) (node (lf 417819) (lf 8265096191712208519192) (lf 417819) (lf 417819)) (node (lf 12691792317210304249880) (lf 138005084799003) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1153056760913526968) (lf 9445831925420820168724) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 3825410057) (lf 1008901980485607470) (lf 3825410057) (lf 3825410057)) (node (lf 55531042086981) (lf 7896161312436369653788) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709958095056) (lf 1153059503383511062) (lf 123709958095056) (lf 123709958095056)) (node (lf 3293449) (lf 1108015258624950320) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9463472261) (lf 3490125) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416805) (lf 109960827043856) (lf 59926672416805) (lf 59926672416805)) (node (lf 121510062301381) (lf 7896161321232462676012) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726091) (lf 138004547862616) (lf 15906726091) (lf 15906726091))) (node (node (lf 95117487743109) (lf 3342711) (lf 95117487743109) (lf 95117487743109)) (node (lf 6936804533563976614036) (lf 95667712540696) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 117112149942421) (lf 9298077847537477845046) (lf 117112149942421) (lf 117112149942421)) (node (lf 13724936101522781798452) (lf 8781541966586139164680) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 99516339626117) (lf 819740898585133084) (lf 99516339626117) (lf 99516339626117)) (node (lf 499765) (lf 117658213859356) (lf 499765) (lf 499765)) (node (lf 2056403) (lf 1130534357481406472) (lf 2056403) (lf 2056403)) (node (lf 114852675792889672658288700) (lf 882795692824231972) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1946329101) (lf 954873077803057219) (lf 1946329101) (lf 1946329101)) (node (lf 5839069255) (lf 123156845821996) (lf 5839069255) (lf 5839069255)) (node (lf 1876131) (lf 1130511269750145062) (lf 1876131) (lf 1876131)) (node (lf 3326245) (lf 9076861034940148318264) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764917767) (lf 3424599) (lf 4764917767) (lf 4764917767)) (node (lf 26941189349415) (lf 6641611572038928285712) (lf 26941189349415) (lf 26941189349415)) (node (lf 7449862215) (lf 7379517380278345973806) (lf 7449862215) (lf 7449862215)) (node (lf 16980484325) (lf 1153059509154873452) (lf 16980484325) (lf 16980484325))) (node (node (lf 1187975) (lf 3506559) (lf 1187975) (lf 1187975)) (node (lf 93696104730989123407757334) (lf 8264916047727113371672) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65427317907527) (lf 9371900862525073948744) (lf 65427317907527) (lf 65427317907527)) (node (lf 69826975162423) (lf 9445804897225986129928) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 10268893331) (lf 13422362659) (lf 10268893331) (lf 10268893331)) (node (lf 1135011022027194524) (lf 7379481341585722294300) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 16980386013) (lf 1130534357749841932) (lf 16980386013) (lf 16980386013)) (node (lf 9445881521099734106334) (lf 9076861023945032040484) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 794653) (lf 963886874261880899) (lf 794653) (lf 794653)) (node (lf 57729796874311) (lf 109963377180726) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564549) (lf 138004547862576) (lf 7852564549) (lf 7852564549)) (node (lf 3522863) (lf 1153029265337024580) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 548871) (lf 3359035) (lf 1071971067906162768) (lf 548871)) (node (lf 125906229436549) (lf 1144052856904466556) (lf 125906229436549) (lf 125906229436549)) (node (lf 128106595147913) (lf 139653010145376) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986798663) (lf 107758045659163) (lf 7986798663) (lf 7986798663))) (node (node (lf 84122371432583) (lf 3490145) (lf 84122371432583) (lf 84122371432583)) (node (lf 16308936883) (lf 7527172381168909221904) (lf 16308936883) (lf 16308936883)) (node (lf 123709085556881) (lf 7379517383576880857140) (lf 123709085556881) (lf 123709085556881)) (node (lf 1144045712696983726) (lf 9445408580458776805384) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1204243) (lf 954870333050617872) (lf 1204243) (lf 1204243)) (node (lf 3825639449) (lf 7896026202248525037592) (lf 3825639449) (lf 3825639449)) (node (lf 48934106603545) (lf 9371954912317672259668) (lf 48934106603545) (lf 48934106603545)) (node (lf 9372058511608756486326) (lf 675621313871790100) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 48929945346069) (lf 918828892922937388) (lf 48929945346069) (lf 48929945346069)) (node (lf 11806492702015303909424) (lf 9371765730346996776988) (lf 11806492702015303909424) (lf 11806492702015303909424)) (node (lf 1827031) (lf 1130494776001740822) (lf 1827031) (lf 1827031)) (node (lf 3187075) (lf 1098986069003108400) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 3260741) (lf 9076897092324469669996) (lf 7158066364012550996100)) (node (lf 1400875) (lf 6641530507245635469328) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 7527091331768779194412) (lf 1679437) (lf 1679437)) (node (lf 1621353597059760200) (lf 1130537660177088582) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1155085) (lf 3260781) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337364) (lf 6346382606463792283672) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135158293) (lf 8265105214304626065460) (lf 64327135158293) (lf 64327135158293)) (node (lf 1990771) (lf 7674728314962298044424) (lf 1990771) (lf 1990771))) (node (node (lf 83418980840614172431630340) (lf 819738699561877528) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1564861) (lf 9298122867041077215256) (lf 1564861) (lf 1564861)) (node (lf 680011) (lf 1130485978969063432) (lf 680011) (lf 680011)) (node (lf 140753864818872) (lf 9445669796933746163734) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 84122774184073) (lf 918833285130903604) (lf 84122774184073) (lf 84122774184073)) (node (lf 97926681115941660810297348) (lf 8265105201110486532124) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 140752589652176) (lf 1130511269615927332) (lf 140752589652176) (lf 140752589652176)) (node (lf 3162391) (lf 882806687940509752) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10000375941) (lf 3440975) (lf 10000375941) (lf 10000375941)) (node (lf 90673421238059478307651620) (lf 123154966773776) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121509793800333) (lf 8265105209906579554348) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224444023324234301610) (lf 138005219033176) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552868493) (lf 3375485) (lf 112711552868493) (lf 112711552868493)) (node (lf 9002857884217955877012) (lf 112160387203096) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653364932) (lf 9298113876334496874550) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16980549861) (lf 936823495189987336) (lf 16980549861) (lf 16980549861))) (node (node (lf 7822122132367603810436) (lf 954848888547205148) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4094074925) (lf 6420241642551826022428) (lf 4094074925) (lf 4094074925)) (node (lf 6510321749) (lf 1130484879725854732) (lf 6510321749) (lf 6510321749)) (node (lf 9445872513900345131196) (lf 8560181053094384680996) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 121508719730837) (lf 1135017065582231619) (lf 121508719730837) (lf 121508719730837)) (node (lf 127008023044231) (lf 116559910174766) (lf 127008023044231) (lf 127008023044231)) (node (lf 1892515) (lf 1130531060959739942) (lf 1892515) (lf 1892515)) (node (lf 3309863) (lf 7674737355146901635140) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208302727) (lf 3178841) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594852390) (lf 7822203192758487072784) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1504262754990161990) (lf 9297978763947629002798) (lf 1504262754990161990) (lf 1504262754990161990)) (node (lf 16980484269) (lf 1130538762775740532) (lf 16980484269) (lf 16980484269))) (node (node (lf 95667176423558) (lf 878285499884830736) (lf 95667176423558) (lf 95667176423558)) (node (lf 135802102669479) (lf 6715398552731947221016) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151126) (lf 9298167929425630068808) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13798700558169410289718) (lf 9445561705045130936332) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 12282175639) (lf 13691543628) (lf 12282175639) (lf 12282175639)) (node (lf 1040447) (lf 8264925057125391384604) (lf 1040447) (lf 1040447)) (node (lf 14832803997) (lf 1130485979774369812) (lf 14832803997) (lf 14832803997)) (node (lf 9408965512754617893054) (lf 9445624769733565399078) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 794641) (lf 1135023662652096579) (lf 794641) (lf 794641)) (node (lf 57729259986953) (lf 112163608428616) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241477) (lf 140746079297584) (lf 15638241477) (lf 15638241477)) (node (lf 3375413) (lf 936857580050448454) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 9076861048134287851600) (lf 1138821)) (node (lf 1026919682161262724) (lf 6420151563962208682000) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128107132035209) (lf 7527055302971760164908) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577798375) (lf 1130534361507938372) (lf 16577798375) (lf 16577798375))) (node (node (lf 110511187435657) (lf 3195235) (lf 110511187435657) (lf 110511187435657)) (node (lf 1482805) (lf 9371846788543219826704) (lf 1482805) (lf 1482805)) (node (lf 15101206673) (lf 7896107282434980642868) (lf 15101206673) (lf 15101206673)) (node (lf 17248936169) (lf 9445471630853560107016) (lf 17248936169) (lf 17248936169))) (node (node (lf 14161191059) (lf 1134996725959720976) (lf 14161191059) (lf 14161191059)) (node (lf 12416639129) (lf 7527172385566955733016) (lf 12416639129) (lf 12416639129)) (node (lf 53332287332425) (lf 9372081014206750490710) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249001705) (lf 882786896731209748) (lf 17249001705) (lf 17249001705))) (node (node (lf 31337759301641) (lf 963864884029186092) (lf 31337759301641) (lf 31337759301641)) (node (lf 614467) (lf 8265042150715703230492) (lf 614467) (lf 614467)) (node (lf 8657838175) (lf 1130512368188047382) (lf 8657838175) (lf 8657838175)) (node (lf 3350935) (lf 1044943972181000240) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3211591) (lf 2483101701) (lf 2483101701)) (node (lf 11745468587) (lf 7822122127965194256400) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947140) (lf 9297978762848117375020) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908967) (lf 138002668650576) (lf 1908967) (lf 1908967))) (node (node (lf 42334217805837) (lf 3285391) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702322573477) (lf 7379400274593406222360) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327403610133) (lf 9372080995515052818484) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880275) (lf 8781532959386884407304) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516339626131) (lf 963853888912908312) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564851) (lf 9372080980121890029592) (lf 1564851) (lf 1564851)) (node (lf 1827037) (lf 1130504670667014152) (lf 1827037) (lf 1827037)) (node (lf 1007723) (lf 7674593222366639472676) (lf 1007723) (lf 1007723))) (node (node (lf 828746454143238280) (lf 900827140072210486) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 125908377247941) (lf 9371954881531346681884) (lf 125908377247941) (lf 125908377247941)) (node (lf 827427) (lf 1130531060825522212) (lf 827427) (lf 827427)) (node (lf 3391773) (lf 891813887195267128) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221666949) (lf 3375445) (lf 13221666949) (lf 13221666949)) (node (lf 130303739076749) (lf 6641602564839673528336) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 9372080991117006307372) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68726792233005) (lf 1130537662458789992) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112711552966797) (lf 3473789) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424767508519) (lf 138548666662936) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002017000365523092) (lf 9371909859828724056118) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443547829) (lf 1062924286098604040) (lf 16443547829) (lf 16443547829))) (node (node (lf 7822230220957885309060) (lf 1144000075715338268) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8389107757) (lf 7527046286976412385308) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 137998104920076) (lf 6241820749) (lf 6241820749)) (node (lf 70927023792239) (lf 8707800041680603316260) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 120958896808076) (lf 954875284275494988) (lf 120958896808076) (lf 120958896808076)) (node (lf 8486466154191170060422) (lf 139649654702126) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876069) (lf 1130538757541249062) (lf 1876069) (lf 1876069)) (node (lf 3457325) (lf 936856480538820676) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1630343) (lf 3342681) (lf 1630343) (lf 1630343)) (node (lf 16040583343) (lf 7379508356586416799760) (lf 16040583343) (lf 16040583343)) (node (lf 6510223437) (lf 7896125293534955274286) (lf 6510223437) (lf 6510223437)) (node (lf 139104127393965) (lf 7305541231908302716936) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 44531361882121) (lf 774698305241579536) (lf 44531361882121) (lf 44531361882121)) (node (lf 105015642742935) (lf 7895990173451506008088) (lf 105015642742935) (lf 105015642742935)) (node (lf 118211661586583) (lf 8265096220299510841420) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880247) (lf 8560172032700990390284) (lf 16577880247) (lf 16577880247))) (node (node (lf 118209782161559) (lf 14228676692) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819292335) (lf 7527082315773431414812) (lf 12819292335) (lf 12819292335)) (node (lf 9298167940976408625308) (lf 1130504671472320532) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8658083937) (lf 9076861025044543668262) (lf 8658083937) (lf 8658083937))) (node (node (lf 417827) (lf 1008923975214694486) (lf 417827) (lf 417827)) (node (lf 57730333745221) (lf 138551887888456) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676901) (lf 1130517868027969592) (lf 15906676901) (lf 15906676901)) (node (lf 3506485) (lf 1062958370959065158) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1138823) (lf 3408193) (lf 1108015258624950360) (lf 1138823)) (node (lf 10847144912193109418018) (lf 7526956208386795044880) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1044945627757707400) (lf 9371729710346070769708) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040911047) (lf 1153059506470518852) (lf 16040911047) (lf 16040911047))) (node (node (lf 900803497552822404) (lf 3228009) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 29140480991253) (lf 9371864802941729341456) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430150867) (lf 7822338320538517733428) (lf 14430150867) (lf 14430150867)) (node (lf 15906709713) (lf 891787497708060680) (lf 15906709713) (lf 15906709713))) (node (node (lf 1220629) (lf 1143993478645571600) (lf 1220629) (lf 1220629)) (node (lf 1007677) (lf 7896125281440327368728) (lf 1007677) (lf 1007677)) (node (lf 12691792317210438565960) (lf 137999715434523) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 17248985273) (lf 1071938082557329428) (lf 17248985273) (lf 17248985273))) (node (node (lf 5972893717) (lf 918829986596020270) (lf 5972893717) (lf 5972893717)) (node (lf 1663171) (lf 7896125283639350624284) (lf 1663171) (lf 1663171)) (node (lf 106390194929471084095537232) (lf 1130533258909286422) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3547567) (lf 127550328864816) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3375437) (lf 4630618117) (lf 4630618117)) (node (lf 15772016811) (lf 94567664025616) (lf 15772016811) (lf 15772016811)) (node (lf 114912724082885) (lf 7822338316140471222316) (lf 114912724082885) (lf 114912724082885)) (node (lf 1908937) (lf 1130537660848177232) (lf 1908937) (lf 1908937))) (node (node (lf 112709673787531) (lf 3162487) (lf 112709673787531) (lf 112709673787531)) (node (lf 134702591025301) (lf 8264843990133075312664) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762089264516544363790356) (lf 9371846809433940754486) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727329415221) (lf 7674737322161552801800) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 117108525703317) (lf 10940022812) (lf 117108525703317) (lf 117108525703317)) (node (lf 2056371) (lf 100066027552796) (lf 2056371) (lf 2056371)) (node (lf 1827027) (lf 74772696489992) (lf 1827027) (lf 1827027)) (node (lf 2056427) (lf 7674674287159932289060) (lf 2056427) (lf 2056427))) (node (node (lf 101165338640520) (lf 1144014369366499382) (lf 101165338640520) (lf 101165338640520)) (node (lf 8412634141899923931268) (lf 109962706092076) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892581) (lf 1130538757407031332) (lf 1892581) (lf 1892581)) (node (lf 3178789) (lf 9445669815625443835960) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1543577607) (lf 3490133) (lf 1543577607) (lf 1543577607)) (node (lf 1062952877763674252) (lf 7822194185559232315408) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5436432455) (lf 7896017207143898185774) (lf 5436432455) (lf 5436432455)) (node (lf 15906726093) (lf 1130537662727225452) (lf 15906726093) (lf 15906726093))) (node (node (lf 7527046286980976582794) (lf 3383707) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 65424633159703) (lf 7379472332187444281368) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232775721031) (lf 9298077857433082495048) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023543) (lf 1152996279988191240) (lf 2023543) (lf 2023543))) (node (node (lf 10256777027746147745798) (lf 11677491246) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16980091061) (lf 9297933718055750565916) (lf 16980091061) (lf 16980091061)) (node (lf 6241755165) (lf 1130517865075179532) (lf 6241755165) (lf 6241755165)) (node (lf 115457101795695841518534718) (lf 9445669804630327558180) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14899724438) (lf 1135019264605519939) (lf 14899724438) (lf 14899724438)) (node (lf 48933166964805) (lf 116560312827956) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258149) (lf 138001997414448) (lf 7047258149) (lf 7047258149)) (node (lf 3408175) (lf 1062957271447437380) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1122313) (lf 3473755) (lf 1122313) (lf 1122313)) (node (lf 3288719377) (lf 9297969740255699828752) (lf 3288719377) (lf 3288719377)) (node (lf 6510223377) (lf 8265096203806836424750) (lf 6510223377) (lf 6510223377)) (node (lf 69826438324271) (lf 6789068426640514777096) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5435957257) (lf 878300893047848976) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651925142) (lf 7379508360984463310872) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 9298122895628379537484) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781975) (lf 9445624755439914237964) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159239) (lf 15033983072) (lf 12282159239) (lf 12282159239)) (node (lf 17114325167) (lf 9297969746852769595420) (lf 17114325167) (lf 17114325167)) (node (lf 8523620447) (lf 137998642118676) (lf 8523620447) (lf 8523620447)) (node (lf 141304359002337) (lf 1062950674377408560) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1466531) (lf 1135024766928781398) (lf 1466531) (lf 1466531)) (node (lf 48933703852041) (lf 139651667968076) (lf 48933703852041) (lf 48933703852041)) (node (lf 9003074085041038983332) (lf 1130534360702631992) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3424567) (lf 9003056051943247773766) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 548869) (lf 3211577) (lf 9445831952908610863174) (lf 548869)) (node (lf 99517413499013) (lf 1144037459110920259) (lf 99517413499013) (lf 99517413499013)) (node (lf 110514274869385) (lf 123159664394326) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274535) (lf 891820486613844036) (lf 7047274535) (lf 7047274535))) (node (node (lf 9740205143286557491204) (lf 3408225) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7717969971) (lf 8264961079325340647440) (lf 7717969971) (lf 7717969971)) (node (lf 14027432137) (lf 9298167915131978907694) (lf 14027432137) (lf 14027432137)) (node (lf 17114718439) (lf 9445399573259522048008) (lf 17114718439) (lf 17114718439))) (node (node (lf 14026940553) (lf 918813493921603600) (lf 14026940553) (lf 14026940553)) (node (lf 3825655861) (lf 7379517368183718068248) (lf 3825655861) (lf 3825655861)) (node (lf 1108007568553853078) (lf 9298122900026426048596) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140204310323415) (lf 9076861010750892507148) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1677910037) (lf 783720897659125804) (lf 1677910037) (lf 1677910037)) (node (lf 8657510449) (lf 7896026204447548293148) (lf 8657510449) (lf 8657510449)) (node (lf 17114603743) (lf 1130538756333289492) (lf 17114603743) (lf 17114603743)) (node (lf 17249050849) (lf 107758045659184) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1335435) (lf 3178821) (lf 1153056753127964760) (lf 1335435)) (node (lf 1035923583015338118) (lf 85771570872336) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15772262603) (lf 8264952087519248678956) (lf 15772262603) (lf 15772262603)) (node (lf 1908841) (lf 1130531063107223622) (lf 1908841) (lf 1908841))) (node (node (lf 13624254603) (lf 3178861) (lf 13624254603) (lf 13624254603)) (node (lf 64324987297813) (lf 9371954874934276915216) (lf 64324987297813) (lf 64324987297813)) (node (lf 8929188018558074372242) (lf 8265096207105371308084) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140753462198480) (lf 7305739390291907379208) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 46732801187861) (lf 774702703288090648) (lf 46732801187861) (lf 46732801187861)) (node (lf 352283) (lf 9298113859841822457880) (lf 352283) (lf 352283)) (node (lf 778333) (lf 138005219033115) (lf 778333) (lf 778333)) (node (lf 140753999134904) (lf 7674584207470803320854) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 5972893705) (lf 1135002771931029550) (lf 5972893705) (lf 5972893705)) (node (lf 46734412128261) (lf 8265096193911231774748) (lf 46734412128261) (lf 46734412128261)) (node (lf 140752589668572) (lf 1130494776941264932) (lf 140752589668572) (lf 140752589668572)) (node (lf 3326217) (lf 1153051255569743920) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000343173) (lf 3539277) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416781) (lf 112159850332176) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306155323589) (lf 8265096202707324796972) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726059) (lf 138004682096728) (lf 15906726059) (lf 15906726059))) (node (node (lf 112709673787525) (lf 3449251) (lf 112709673787525) (lf 112709673787525)) (node (lf 9002857885867424759972) (lf 98966247473176) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007206597) (lf 9371864823832450269238) (lf 134705007206597) (lf 134705007206597)) (node (lf 13724904574675183108148) (lf 9002902895471056437256) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117108525670533) (lf 900805692213452828) (lf 117108525670533) (lf 117108525670533)) (node (lf 499757) (lf 123155772080156) (lf 499757) (lf 499757)) (node (lf 2056395) (lf 1130537656016338952) (lf 2056395) (lf 2056395)) (node (lf 114852675792889672121417788) (lf 9445615761434799013924) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663780156267462668) (lf 954873085252239432) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 98531217821732469624815622) (lf 100067235512366) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925351) (lf 1130512369261789222) (lf 1925351) (lf 1925351)) (node (lf 3162407) (lf 9445795916415010439224) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4765048839) (lf 3473751) (lf 4765048839) (lf 4765048839)) (node (lf 61026184060967) (lf 6715398548333900709904) (lf 61026184060967) (lf 61026184060967)) (node (lf 12322920488879407054918) (lf 7527091332868290822190) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 15906676941) (lf 1130537662861443182) (lf 15906676941) (lf 15906676941))) (node (node (lf 1433745) (lf 3539327) (lf 1433745) (lf 1433745)) (node (lf 93696104730988573316399126) (lf 9297933715856727310360) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65426780905495) (lf 8265105225299742343240) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975031351) (lf 9445831918823750402056) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 100615582834835) (lf 13423108168) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564735) (lf 7527055294175667142684) (lf 1564735) (lf 1564735)) (node (lf 15101304989) (lf 1130537656284774412) (lf 15101304989) (lf 15101304989)) (node (lf 9445881521099734106302) (lf 9445561719338782097446) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 204817) (lf 963886881576763476) (lf 204817) (lf 204817)) (node (lf 44535120453641) (lf 112162400469046) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852564517) (lf 138004682096688) (lf 7852564517) (lf 7852564517)) (node (lf 3178801) (lf 9445777908613570691140) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 155659) (lf 3391803) (lf 1098992666073038928) (lf 155659)) (node (lf 810742502000967812) (lf 5756068777307456864272) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 128107132035269) (lf 139654889193596) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986798631) (lf 138001863344196) (lf 7986798631) (lf 7986798631))) (node (node (lf 110510650499207) (lf 3514795) (lf 110510650499207) (lf 110510650499207)) (node (lf 12282388627) (lf 7822320286348798918672) (lf 12282388627) (lf 12282388627)) (node (lf 14027432081) (lf 8264961099116549947444) (lf 14027432081) (lf 14027432081)) (node (lf 16040960233) (lf 7305649318299359805448) (lf 16040960233) (lf 16040960233))) (node (node (lf 1543675923) (lf 963849490866397200) (lf 1543675923) (lf 1543675923)) (node (lf 1405154423445291032) (lf 8264961083723387158552) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 53332287348809) (lf 9372081013107238862932) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249001717) (lf 7674584206371291693076) (lf 17249001717) (lf 17249001717))) (node (node (lf 1677910025) (lf 918828887084392492) (lf 1677910025) (lf 1677910025)) (node (lf 1597507) (lf 7527172387765978988572) (lf 1597507) (lf 1597507)) (node (lf 2089183) (lf 137998776008726) (lf 2089183) (lf 2089183)) (node (lf 3195139) (lf 1153029265336860720) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1089541) (lf 3293509) (lf 9445831973799331790956) (lf 1089541)) (node (lf 3154485291) (lf 6715317483540607893520) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162629) (lf 7822239236948668891180) (lf 59928820162629) (lf 59928820162629)) (node (lf 1621353597059760200) (lf 1130538759688732742) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 24740957921293) (lf 3309933) (lf 24740957921293) (lf 24740957921293)) (node (lf 101716973740197) (lf 6420169582758764707864) (lf 101716973740197) (lf 101716973740197)) (node (lf 51133264076869) (lf 9371909858729212428340) (lf 51133264076869) (lf 51133264076869)) (node (lf 7986913395) (lf 882780299661443080) (lf 7986913395) (lf 7986913395))) (node (node (lf 86321931657363) (lf 900827138058944536) (lf 86321931657363) (lf 86321931657363)) (node (lf 1548467) (lf 9371909843336049639448) (lf 1548467) (lf 1548467)) (node (lf 1007699) (lf 1130493675550572552) (lf 1007699) (lf 1007699)) (node (lf 2056315) (lf 1153003976569585686) (lf 2056315) (lf 2056315))) (node (node (lf 101715094462613) (lf 963869282075697204) (lf 101715094462613) (lf 101715094462613)) (node (lf 97926681115943859833552900) (lf 9298122869240100470812) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843877) (lf 1130512369127571492) (lf 843877) (lf 843877)) (node (lf 3277079) (lf 8560172056890246201400) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074117765) (lf 3457359) (lf 11074117765) (lf 11074117765)) (node (lf 90673421238059478307651596) (lf 138548129792016) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886822541) (lf 9298122878036193493036) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 140754333728856) (lf 1941613) (lf 1941613))) (node (node (lf 95118293049477) (lf 3391869) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002857885867424645268) (lf 116558433779736) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 990909030104334484) (lf 9371900852629469298742) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980549845) (lf 8560226073697495678984) (lf 16980549845) (lf 16980549845))) (node (node (lf 7822230220957885309074) (lf 963856087936163868) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4094074909) (lf 6641602571436743295004) (lf 4094074909) (lf 4094074909)) (node (lf 6510321741) (lf 1130485979237498892) (lf 6510321741) (lf 6510321741)) (node (lf 9445872513900345000124) (lf 9445624768634053771300) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 103364630315148) (lf 1135017070347386952) (lf 103364630315148) (lf 103364630315148)) (node (lf 1035945575462789314) (lf 117659421818926) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990891) (lf 1130533259983028262) (lf 1990891) (lf 1990891)) (node (lf 3326247) (lf 891820484265033796) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355786375) (lf 3211609) (lf 13355786375) (lf 13355786375)) (node (lf 11745452199) (lf 8264925050528321617936) (lf 11745452199) (lf 11745452199)) (node (lf 1504262754990112838) (lf 9371765740242601426990) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 15906480301) (lf 1153055653616320539) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187857) (lf 702640711203520528) (lf 1187857) (lf 1187857)) (node (lf 135802102669463) (lf 7379481339386699038744) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215052822) (lf 9371954905720602493000) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13798732086115580952630) (lf 7305793435686459179020) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 14429659287) (lf 13691805772) (lf 14429659287) (lf 14429659287)) (node (lf 4228309039) (lf 9297942725255005323292) (lf 4228309039) (lf 4228309039)) (node (lf 16980353229) (lf 1130493676355878932) (lf 16980353229) (lf 16980353229)) (node (lf 2105473) (lf 936839987864404006) (lf 2105473) (lf 2105473))) (node (node (lf 303139) (lf 1135023667417153620) (lf 303139) (lf 303139)) (node (lf 48933703852101) (lf 116561655005256) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241445) (lf 140754333728816) (lf 15638241445) (lf 15638241445)) (node (lf 3391797) (lf 8560226107782356140102) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 9445804936808404729936) (lf 1204357)) (node (lf 8412526040113556504708) (lf 6641512492847125954576) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1044949476249747652) (lf 7822203208151649861676) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638257863) (lf 1130537660042870852) (lf 15638257863) (lf 15638257863))) (node (node (lf 684626317392527492) (lf 3342691) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 31339638579237) (lf 7822338300747308433424) (lf 31339638579237) (lf 31339638579237)) (node (lf 1008921229187940496) (lf 8265042163909842763828) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16040927441) (lf 9445480638052814864392) (lf 16040927441) (lf 16040927441))) (node (node (lf 12013723795) (lf 1134986279256612880) (lf 12013723795) (lf 12013723795)) (node (lf 12416622745) (lf 9298059816646293913624) (lf 12416622745) (lf 12416622745)) (node (lf 53332287332377) (lf 9372081019704308629600) (lf 53332287332377) (lf 53332287332377)) (node (lf 17249001657) (lf 891794095985967124) (lf 17249001657) (lf 17249001657))) (node (node (lf 48929945346057) (lf 1008900880973979692) (lf 48929945346057) (lf 48929945346057)) (node (lf 680003) (lf 9298059818845317169180) (lf 680003) (lf 680003)) (node (lf 6510288977) (lf 1130517865746268182) (lf 6510288977) (lf 6510288977)) (node (lf 3449251) (lf 1153030364848504880) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630585349) (lf 3260743) (lf 4630585349) (lf 4630585349)) (node (lf 11611234443) (lf 8264843985735028801552) (lf 11611234443) (lf 11611234443)) (node (lf 100344237589254090412032012) (lf 9371765739143089799212) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257865) (lf 1130531063778312272) (lf 15638257865) (lf 15638257865))) (node (node (lf 80999653353768227677749252) (lf 3482023) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103916265447589) (lf 7526974227183351070744) (lf 103916265447589) (lf 103916265447589)) (node (lf 51132995510293) (lf 7822320307239519846454) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880243) (lf 9002893888271801679880) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108525670547) (lf 1008889885857701912) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564843) (lf 94568469331996) (lf 1564843) (lf 1564843)) (node (lf 1810643) (lf 1130511267736879112) (lf 1810643) (lf 1810643)) (node (lf 2072827) (lf 936838887815643172) (lf 2072827) (lf 2072827))) (node (node (lf 84122707067016) (lf 918841538581725238) (lf 84122707067016) (lf 84122707067016)) (node (lf 117111747289221) (lf 9372080982320913285148) (lf 117111747289221) (lf 117111747289221)) (node (lf 942183) (lf 1130533259848810532) (lf 942183) (lf 942183)) (node (lf 3473693) (lf 8560181064089500958776) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221798021) (lf 3391829) (lf 13221798021) (lf 13221798021)) (node (lf 846771849111306380) (lf 6715389541134645952528) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8707854109071898132620) (lf 6715425586424339398702) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13429788191944845590572) (lf 1130538761970434152) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 6346382602072256233604) (lf 3506557) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 65424767508503) (lf 139648178307096) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269653250196) (lf 9298167919530025418806) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16443416757) (lf 1071931485487562760) (lf 16443416757) (lf 16443416757))) (node (node (lf 1237015) (lf 11544059948) (lf 1237015) (lf 1237015)) (node (lf 8389107741) (lf 7822194192156302082076) (lf 8389107741) (lf 8389107741)) (node (lf 8389369941) (lf 1130504670935449612) (lf 8389369941) (lf 8389369941)) (node (lf 115457138711704186634747998) (lf 8781587017975575740452) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 990895282651824268) (lf 963882476215304259) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1035945575395639430) (lf 100067638165556) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315726437) (lf 1153059504457252902) (lf 7315726437) (lf 7315726437)) (node (lf 3506477) (lf 8560226106682844512324) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11208417415) (lf 3359067) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664260774) (lf 7527082309176361648144) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5436448785) (lf 8265060175009817395246) (lf 5436448785) (lf 5436448785)) (node (lf 9298226494919463764140) (lf 630578720528236552) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3288473613) (lf 878296495001272336) (lf 3288473613) (lf 3288473613)) (node (lf 135801968320663) (lf 8264925054926368129048) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164759) (lf 9298113888429124780108) (lf 135804116164759) (lf 135804116164759)) (node (lf 17114783975) (lf 9445615748240659480588) (lf 17114783975) (lf 17114783975))) (node (node (lf 12282159251) (lf 14362001443) (lf 12282159251) (lf 12282159251)) (node (lf 1564855) (lf 7822230220953321111580) (lf 1564855) (lf 1564855)) (node (lf 1826911) (lf 1130511268542185492) (lf 1826911) (lf 1826911)) (node (lf 8658067553) (lf 882806686598234160) (lf 8658067553) (lf 8658067553))) (node (node (lf 1351843) (lf 1008923970718318659) (lf 1351843) (lf 1351843)) (node (lf 48933166948361) (lf 139651399532616) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547845) (lf 138001058037816) (lf 16443547845) (lf 16443547845)) (node (lf 3522869) (lf 1071965570348023878) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204359) (lf 3440961) (lf 1153051255569743960) (lf 1204359)) (node (lf 10847144907794593103878) (lf 7822104113566684741648) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1044949476249747592) (lf 7379508371979579588652) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040911015) (lf 1130517868967493702) (lf 16040911015) (lf 16040911015))) (node (node (lf 900803498022609030) (lf 3260777) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 64324987412517) (lf 8265096187314162008080) (lf 64324987412517) (lf 64324987412517)) (node (lf 16309199059) (lf 7896125296833490157620) (lf 16309199059) (lf 16309199059)) (node (lf 17248919761) (lf 74772696662024) (lf 17248919761) (lf 17248919761))) (node (node (lf 46731190509587) (lf 1144021517400522768) (lf 46731190509587) (lf 46731190509587)) (node (lf 516147) (lf 9298077831044803428376) (lf 516147) (lf 516147)) (node (lf 103971162662587912732344344) (lf 16844718107) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16443580601) (lf 1153002877057957908) (lf 16443580601) (lf 16443580601))) (node (node (lf 31337759285257) (lf 954858784151855150) (lf 31337759285257) (lf 31337759285257)) (node (lf 1728707) (lf 8265060165114212745244) (lf 1728707) (lf 1728707)) (node (lf 141302345490641) (lf 1130534358420930582) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178761) (lf 129749620555824) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483200005) (lf 3391821) (lf 2483200005) (lf 2483200005)) (node (lf 8633859947400709554314) (lf 95667175669776) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886871749) (lf 8265060173910305767468) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449976939) (lf 1130538760359821392) (lf 7449976939) (lf 7449976939))) (node (node (lf 95118293049483) (lf 3252619) (lf 95118293049483) (lf 95118293049483)) (node (lf 103915996881045) (lf 9297861658262689251352) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726248130400632852) (lf 7822338321638029361206) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329300533) (lf 891787498916200456) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 99516071190661) (lf 774708756574732316) (lf 99516071190661) (lf 99516071190661)) (node (lf 2056363) (lf 109961632350236) (lf 2056363) (lf 2056363)) (node (lf 1827019) (lf 137997836812296) (lf 1827019) (lf 1827019)) (node (lf 2072701) (lf 9445561718239270469668) (lf 2072701) (lf 2072701))) (node (node (lf 101165338624136) (lf 918844286085726280) (lf 101165338624136) (lf 101165338624136)) (node (lf 8412670170696942895236) (lf 112161729380396) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925349) (lf 1153059504323035172) (lf 1925349) (lf 1925349)) (node (lf 3195173) (lf 1044936275599753272) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617319431) (lf 3539285) (lf 2617319431) (lf 2617319431)) (node (lf 8707709974640019669132) (lf 8264916043329066860560) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6376005703) (lf 8264952088618760306734) (lf 6376005703) (lf 6376005703)) (node (lf 15906726061) (lf 1108015258624950299) (lf 15906726061) (lf 15906726061))) (node (node (lf 7527046286980775231620) (lf 3408255) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93696104730989123407855654) (lf 7527046284777389129752) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426915254343) (lf 9371864833728054919240) (lf 65426915254343) (lf 65426915254343)) (node (lf 69826975260759) (lf 9445777875628221857800) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 84023517546404981246148614) (lf 12080021539) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12684992669) (lf 9371720694350722990108) (lf 12684992669) (lf 12684992669)) (node (lf 8389369885) (lf 137998105247756) (lf 8389369885) (lf 8389369885)) (node (lf 141304358953199) (lf 1044925280483475492) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 237593) (lf 1135019269370642508) (lf 237593) (lf 237593)) (node (lf 57729259987013) (lf 123157382692916) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852630117) (lf 138002668585008) (lf 7852630117) (lf 7852630117)) (node (lf 3440943) (lf 1071964470836396100) (lf 3440943) (lf 3440943)))) (node (node (node (lf 40133852274697) (lf 3490139) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288702993) (lf 9371756716550672252944) (lf 3288702993) (lf 3288702993)) (node (lf 53331750395977) (lf 9298113871936450363438) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523735087) (lf 7305577260705321746440) (lf 8523735087) (lf 8523735087))) (node (node (lf 44533509398537) (lf 878301992559493136) (lf 44533509398537) (lf 44533509398537)) (node (lf 9076626847213796245654) (lf 7527082313574408159256) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568553951430) (lf 9298167931624653324364) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577781943) (lf 936825694213242892) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429642887) (lf 16912769148) (lf 14429642887) (lf 14429642887)) (node (lf 2089151) (lf 9371756723147742019612) (lf 2089151) (lf 2089151)) (node (lf 778327) (lf 1130531059751780372) (lf 778327) (lf 778327)) (node (lf 2105599) (lf 1071957873766367280) (lf 2105599) (lf 2105599))) (node (node (lf 1351717) (lf 1144031961552699459) (lf 1351717) (lf 1351717)) (node (lf 57729796874249) (lf 117661971955796) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 1130537659237564472) (lf 1892455) (lf 1892455)) (node (lf 3473719) (lf 9445777909713082318918) (lf 3473719) (lf 3473719)))))))
set_option maxRecDepth 524288 in
private def p34807 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46de24e85028d631ac42fb85d2a36712cc1d648bd917a10047a8504b8732412a45ec8bd0f5a180c8d986ed0b6218bc45088830f4a46d40cb8f50a36b01740af8003010d46ce2718f50a3630b748d151af9032228c31551ad806a00c4774519587260f1c0ae9195106d46ae30684e7078d46a68bb80611142021c8d3c8830f490c06310806f07a90bfe17f833506014696022810322c1440e0f79102a34707c48cd51a183e20b5411091270c61467e346877f0ed146760f8821f226a021a8cdc60700c608828ccc39b079d062e0f8810f03160b4c110815f232f1f2c8cac8b50f5d0b3e03a83d285970b3c19782caa11701ec845519382de16342815191827a15b4268518da31a463e3bb8775181d4636605918b8ee630328c4c53b0a6a0de43b451878df6131a8c2c1f7009e083a8c1c11102954606248916ca2ff15842d2517d804a030482b517b8e62156c05990f90caa093c8bcc8d50fab22dc3ea47d9904a1f628bbc6050c5d45d6117826aa2e717ec10b5171898a152206bc0a301ad08ae1bb837b045545be1ba82f8a2db1e2c2d5516b907e2344425503d84d61ccc81e51699032228a101c1ef007609241015167822205428b2c5bd0b7e1a343525163814603b28b0c0a301b5457e088915d814600b2835d06b0a91456e311822aa2b303b411b80a304bd16b61af82588b5716b429a85aaa2af239c40bc32b104a205a8aac2e122a723843fec8c70ff945461cc85f7078215b426581d2a29f0e642fd90cf026e0f02879c1ed21e545362c485a4a297028c06c5149893e1ae28a3c835228b232c45c514383f608dc016514185aa088289fc0210ba544ce01a9132a27b0e4c03383c6917722d445d513b85120d0289cc1f90c3e174a89bc221226b411c3cf513383de0f9c02f8203226302143dfc7bf225f232c3d0512d913a1fae45f87eaa25718b4894c21f224f411c44c512591921f9a891c08510664486464879ea23f0ffc1f28d38a23b37fc1508d84a23712ec88cc8d310b3231c42c511780960efa88ac5d30e761ad42a4511380aa0efa888c32b10362374406510f86d60e323a1c34b0e8544361c883aaa2172324419510983de080a3a1c7310e853c2e0cd818f034a3c2a359c73b0d65441e1c885db07e20eaa882c1c515711ace3598548a2070a842ee803f040944062ed83f50c5d43fe18787c71192201236cc6d90e9d43f6088814ca1f7108c2a7843681c3163c1bf876a81bb037400a80e0a09b0ddc826470b8e72162c3858768a1f30d5432a8746a1ef153428a859ca1eb1cdc2b586cf0ea543ce0f381e115791d462b7875082ab1cdc3a787510d6217c42e9414f829e005c0aa40a183ee01242fc82bb0429027e0508013013d43c6035809e8f2301541dd478f894a00ac00f85030a0218841e9401180221e443c750ef8c9210aa875c07921d543b639c86f10ed214f435c50b191b62212006c00d000242c2875c39b09fa43a631083d6a1cf17b41dc50e583f20bac11450e38a4242b43d150e18bba080a562cac50cfe2b5a263c3790ecd130e26184c70a91202630c82288f271804318478d900a20243c68793117a227c86fc6ed0b6218ba859c00d000242ca86ec56908ad436e36b8728a1b301540a850d780aa132c0a850d591922262096c79310e61482005c00b000204b418750d38222060a3b6c7390ed9434645a8808a19f0e640fb80570059433615a82c1068104b609687ab100d432e2548520a19317cc22583b8a18f101485a50c58be6112c1e050c3a18218ba3fbc00b00021fda3d5c8cb0f5522ce46488b2a18342ec44d50bf8bf6015c1de50bd910620ba3fbc12d0fee148285dc8cb0f7d42e626c8520a16f102485ac61721511f1608983408f2b1e543e250b38bb618bc83e83aca163148484183aca15f227c856c8b510e542ae1cd83d0a1530e6c1e950a58c3a189413b504187364292427d041109d429e42488cca14b18941e950a38c4608a2850c1f90455427e2b39034a13b0d7c819509b828e04dc01650998266050401650338ada40ca84bc569099d42561cd83d6a1270e6c848c62507ad42062b6813d09ad212646e8848915722fc45547f7a1021eaa3cec79d0fed423e39b8750a11b232c414508b8c4a08a2430c8dd10c11e663cc884e8fa723443e9508990c223744664869911e21a23cbc79710c9421e3fe88c71099421641788830f85420e4149081919621ba06ac57101a941ee2b9907a8ecf1ce43b3507f8c5e41f641488cb113541ee1b181d4a0f31fc446388d2a0ef08d413b507591b62332839c0d103a941c60fd81fd068141be11a825ca0a31cc4828505386d2414a3dac8d10f6941b682d838ca0d704640ee5069903a1fbe46887eea0cf0e741cf8548a0cb126c25f5063893613b2830c07907a5417e144905d846a0d641a0505b919e207282cc35b0276074a55acab503be079c5184ab59436078455a505783aa07441ad8150a0ab09ac19182e0a0a70a1417050518abe1d12827c143037d41360b681dca09717dc1df50498f7a411e46487c6a08b239c1c688238f3a208a821c26b0fcb1e743f248938f1a224c2dd503da07a1d6a820c8b711c540fe135903d91c61f8645b87e08fb723743ed503b822200b281cc49d09a1233e46888ce91b7237446d5037815a097206ac0d5206b0d7c0ea479b8f361ee2819c13d03a5) (ReplayFast.packedGroup 6 0x185c1cd805b07b227d603d83d2901320244fa80691d2127d67a4805b07d63d42454c8cb115120267a4805b07b23d4c8f587210e323d447ae8f5b07d60f7426f8e911e86012c04e81b1062a3c9c28285ab0b3233444fa82dd10123cd2901c2d521fe022a900c2470bc210cc8ed51fba24a0a02406c047013916d63c185870b5105d646e880d0655016e0ba807500b50f3e30b83ce80b705d402d8f531e9247ec2da806b00da3c9c79a86110e321c7c7a88f5b1eb213848e886af05ba1c2a2dacf5302ea47ec7a48e910e421c647a88f5d1eb60bd426f8833119221b42da51ff834212d429051fd81f602228fdcf3d1e92016c7a880731e6a444c0388f26a22713841c986112226135e16991d682eb05d47488f5309ae47e61cd8617081a0f4a56bc1f9211522e604586af0dda2b5c3e7451d835a027226bc1751d223d4c7a491eb0e421c6438f8f511eba3d6c7ac860d09be1abc26b8f270362475479a806723a220d441c88331196220c46488291172230c43686e923f202742098f430bca12c436187710a3947e6017804b237a3d0a26bc60d072601948d588391106230c37682d105ba3cd40fc880889a7134c29b84d6a3c3019c8f051f7833a3c3a8fac19d1ea147ce0c98f50a3e30e641df51ef83523d42889d113078d47b62b681d0a3d7445c79e5125a24a1f1a8f4c0410966043c1d6815f23cf209c2dbc8c90f5905d62db81748ebf0b4c11045b3873201443af42d78b6616c42d784e723560b5c385c8390e161bb28f0d1d12226022e0f8808a8dd70b5416986eb1eb5476e31f8658a38f028c07780eca383173401651bb84c603b28d6c39305ba46ac8eb9113a38e20e2405c39b0bd60144202875f889e0ef2226c44d088215222dbc0fb1e6d0ba64658829237905d67a9817505d116d60d382f18b32148a0bac5b50b6216bc2db8f5522263d6c0ba8f3500be0bc479e87210e3e3d448e08f5d1eb20e6c30b880b0bca1e9c7a18819080a23141ea84d90ebe1ba2178c05f05aa08843e388c90f3e02240d58f5082eb444c0ba82f11e7905d630c81f900fa0c148ed8f4907363d440d5863d07aa2b2c11481750379444e38c91ad1e79439637885d28b6f177c7ac871f0e3616dc79e42f580c24742178c71f1eb23d447ad81f90c3208a487282d11e4e0bc47a4839b23c2065c02e82f485e3065c30682f0a17313641eb4ad79032231244ac8cb112a16ea385c88311851bbe0fc822885eb00dc8de912f01050bc6030839309c20f1c4198837119222d43cf87af0106000c0af42e99ea60bc42f591131ea21bbc79e871f1eb20ba479a805f10161e843d388cb103220a443a81a705e90ba638c8f5b0e423d7430b81f921ca3c9c114819709c60ba418a8ad10e161d7c56b42f58c2e0bd42028f43072200dc8dd42f587360f5485c84a905e945060f8805f0117183c8a040898112000404551e585da08a28efc391006e0eb2889c2f11ea63d2403091df1e6a07c43088f5123821c6479e81ab01121e9444187cd043e1a3c8898f56a3c713642708f2721a706bc86951df9e923d4c0fc861923be3cf487287191ea23c9c1148f5b0a0a065c27391d2a3bf3d248edc0611ea206ac04487a7103220ec8e88f5b235b1c542db475f8eaa1a3c7ab46ef8d3616de7ae83871e6d0bc67a98f550ebe0e6c7a882f11e6a017c2db8f3d10161e8446588b90e421c6438f8f5d1eb63d6435787410d8612a425884b51e861bbc787511384ce3cda405c617073636c40448085032e06840178037235a3c9c7878f43080a17b41df83bd07aa1274264844109f615222dbc05f1ea2185c1cd81ab01121e843d288cb110620a445c87cd101616dc16982d51e4e3d6c27e91da8b6f07c41cd8221061e16dc3078f5b0e2a1c447ae8f590e820a943618f0f095212c47a186ef880a17b488946eb89fa3c9a178cf510c2e07e41788f3d21ca3c9c114805d032e0b4417680891eb61e9c271881910ea231429186eb0e421dd47ae42f183f23d54178908a85eb12c425a8f4322263c3a178cf5103f2185c1cd82d10dde3c9c17882f523be47867a1840507a5477e0d5803723be022c897d12f1051477e0d58db1072200dc1d683ab0966022c25484331e1e1e94774811111060134405802d061e029414a834123bb07240a946ef85a23d440d5805d01121e843cf88cb119220a43d691dd1eb6138c0b046eb8dde16dc37551dd8c2e0e6c38091db8e220f547ac84051e86476601b91bc8ebf1d7c7a951d783e2184411051d58c32439289bc1f1032a0b4c89b8088a39f0444787475f8ebe1c648e0cf491ea201847ad91d1106623243cf91c08ebf3d248e78f350c2207c47a8806107263cf40d580890f4e1e9440c888310761f348e883c70442087c7ad84d905a2098c79b82671eae173c3af83871eb9473e7a88f4903f218648e790e504523c9c17684e1032e14148e9c31515a1473e7a88f4900c23cf40d580890f4e206441d887523a23d6c8e991cf1e4d474e7a48f5123a23d6c27085230b321c547ae51d18726183426f83c6a39f18640fc82f7045147361bf91cb8b1e07728d7d1af0f9d472615e8150a38f220c3e651c58bae18ba2e7c61b0e1a173c34651c38c5e442c44c51c1834e02228dfc267043d46f61c885e5237712c41d65117870a3cda283c39b080e445a282c5050a7a141a8dcc07b2081)) (q (ReplayFast.packedGroup 6 0x1eb4862815b05ba43a47ad415b80c6056a862c4d902b9230e299832b118621fa3e5c06303e21f2c8cb919a86032024031822900de0c0416e8f5b0c4242a2180c06304523d44180880900de016c30391a30f9e206445188c52152016c31091e31eb542e61148301101201bc02d880d013a3c3c0258f4320bf0e442ed83f523d10c061cd880909b2138c1808f5aa0af42e42904f55808246ca374c61d215108a61148f5123ee202482f8f2700b608a40c2804702221ba42ea85d90bae176c7ac8f551e86132c1cc814d0782431422790568dd3417c7938111101201ac02d8f491ea20fa43748229030a0b5e30282d721aa45da82fcf51032608a22d9c5f30b653d761ba905e8f731ee419588c3911e2052374cf350452230c78786e9244516c6404886d1eb6016c2d88f5d0e3a482a374c80900da203402d8627082e0e640c28047012e47cc90f8f268b63202403681f900b61ba43148f570b62187c90486eca44708a48f7d1ef1e7947d614a8150918747d4114486d80da479225bc8190f9d08a6404886d045206cc8f5422980b63d247a883e90c0a0e4c11484b6906714dc27f42299e923d4402d83e904522024436860500d6044416b88c9113218c216bc1f107261f1c4198221078e0b4426c81828453202479a806d00b63d247a883e90c0a0b5c8f28f5b09be474441c88831142230c314880900da47947ad805b0b6217643768f5905a208a290fc1f9243b04448aec0e300590b5e7a48f5110da3cf490e8f2700b618141c983e909c20f1c41c8883114207e490f8793220245dc0158f571e860b5c30f915d1eb548767a88f490222487441c88831142487e02d83e90c0a44048bb920f238a1e4c7a185d51eb23d547ab83990996190c86c86cb22714876404806d00b60fa43028393078e474426c8f5b05ee060a90ac10d005944a60f8879304ce44a2436cf491ea247ac787886d1eb61c5c3898f5d1eb212d402d83e90c0a18c444f88b510e61664292486d80b60fa426f91d1106623244368521096a3d64178c71d05e23d72895c1f104ce44aa848c183004a03b2114c80900da47947ad81f900b608a430f8f5721221ba63aa86290b621ba24fac5d90c5112de79384e1078e20e444188a113e912ae020910120fa46ca1d5c0410726226c44c88cb119220a441983ab075a0f1c25b84ab0afe108c432c53310ca13b2909c08b224f449c31750a383f20bdc851517d8ae245f28f2c1f923c9483646291e38dda16c4315485791a2215a8d9c3910bb646ca45ec2dd1179474e1c99214a343181c8d0400b9b6212a400582a509863d628b8c07b212513262649170a2bb016c31791c50bb23d547ac86b10c861e4c7ab515b8972437e1c883aca1af07c4110475f83e2181c3af4e9180ee07e417b915a9013202479b48bd8c0e07c411087cf1032228c46290de90133a447a8880909b222f47a490d71e4e13f40d3805b1eb6180c200915d10321e9c8fe515da426016a86bc05b0802065c8fe805b08021e9c40c88a313ea16bc31949f58c62016a45ec05b08020e4c3028061078e069c4fa480980b63a447a8840122ba22f490f88091e4e44dc79a860723a61f3c3e388191192228c3cf91211e1e06bc08891010c5e3d0c2ec8f59057a435a89bc1f92439202690f805b0802065c89b8f3523a620243e351d380b6181c1cd8075244e0f5a89bc1f921160bb47ad84e323a5448601981a1010d424638e8f5c917b45741cd805b1d223d442008f3d117a3c9c03c909100f2016c8758f5b0c06424c8d08f34917b06ac02d8401226e3cd40fc908b23c60b447ad91fd224222f289bc05d00b6100430380fb226d478e310839b2445457602d8e911ea210043138f49083e1814030915d17e2137c7ad91e31e1e00cc0d080870f4e206490651e380b610045f884df1eb6138479382ef00e2478a906c8a32419485627083c6a2bb3a447a4806100b618147a88627083e100479e81ab17e21384793915d1e1e00cc90a515d9d22016c7a8840112ce25ac08880fb148a042c038804d22b9489e312861d1e6a3d5c8dfc1f1237d424602f90911e69487e02f921f03f23cd2912c1f905da422a911c07b07ad4886299886590ca231c43d521f80be017479a8f27243b0bac845521b80ea425290cc5db242f18043165215810e1e9c40c9213914618c2908c0f301091e9645088830f4a47f2907c5d922ed479631191e4a41b1c4c905c62d0bb23d62904c2d1045145a60cd8086a0c31e9c8b4862c9ea745a43d349f580b60fb4419880991921e7c8fe418ba25e021a02dc80900b60f647a986170736062c83047cb821e06340af418b93ea018c0c58f530e323d6c30781f105ba1c7c7ac86af1ea2138c37688c1116a1f2c110480d83662032903d135010141868308f26a40b0e6c03c84fd07a927d67a988090c2e0e6c02d83d913ea3cd245cc56909a10f3e30b83bf87360efa0c5c8091ea6185c02d83d90736062c1dfc06f07a5062e9028f351e7a20241cd805b07b23d4c748805f240e004c03c8f2705a60f3c7ad860f1ea2138c1fb88b903163d0c7ac8f0f0bda132c1df43cfa40e00840098e911ea6202430b839b00b60f646d88f5107ee3d0c2f683bf077a15a41e784f309f21bcc2a484270ba50f3e404839b1ea6016c1ec83ce9173017c30788b8a40f202402d83d9216a3d4a902cf531012) (ReplayFast.packedGroup 6 0x22fe31283d4917b185c1ea48b780ca465245ac05f233922961f691a89147181c89548978c0e44a2447c6072425223602f92029107019c889488186aa45ea43fc057229d21f639e854880b70e6402d487b87d2483a358c3990d6121e603391ac90ef0e4c8d544d780ce135a439c1ef21c121be39890f88db31cdc36c485d88ea43ea429c57120e51d263988748840307bc100420583de08120e3c1c1038d0ea61c883a8875f0e441d74845860e414a1e3c393078d087e0f8821e843b07c410e475d8e661d723acc7330eb11d5e39987568e8b1cc43a247478e621d1a3adc7330eb520961fa8f549007209440147bb904a1eea3e7c88f0f9d210e447888c907f223c42e4819911e21123d3c8190f4d20e644188388c8322dc320482f916e210a3f8c8c70fe11f1e46887c68f2323443c8482991a220fa404c8dd10111fe646e87f8902b22d44604813917e214a3d4c8cb0f51190645286408b77225c2dd4533910214ca408c87b0a65203e43e8532901321dc29947cf90fe14ca3e3c8790a650cae40a832a8f63204419547af90260caa3c8c80f06551e362b3914c8ed7019c8eb42f587d60bd2167c39b059d08ae0fc822a8ed307dc8b947658e764522101c5e304051d4e1ce90ee8ea31cdc3a8474f87321e423a6c39921911d2e1cc90e68d731cec35c423f83f608fa375c7390ec9193639c87688b631ce43b5422783f2089a215c39d0855085e0fb8216842b07dc10a421183ee0842109c1f7042508960fc822487770e641dd43c187320f0227dc73d0c9913d639b874e89571cdc3a644a78e6e1d2a1eac39b07a90a4e0fe829287af0e7c253420f83ee083a1e9c7370ea50f461ab9050877b0e641de43b987320ee21d6c077214509863109204845301dc8ea40e18e7203820adc399217d016e22483bc8017002c7a4822900ce3cd40fc880902b601ac02d91171e7a0bac073822480b70eb4005880902b601ac130805b0c4e025c0258416875b09840058f491012056c035805b21e20274081804b008e3ba47a18f0f038a0f7c59f8acb23da073c5f7835b024a2f62130c80902b606c48f5400d82ca00b2005c00b02b6003489b91ee801b016c404800d080e3d0c7a883d91e6a181c0f8800b030a056c03584ab22023c3c44d88991196232441487c704c23cf41d68001007a087c77482630206465c07642619ea206a4005400d9e6a002c1cd880902b601ac1e883d309ea13ec2e685bd1ea206a479e805b0c0e002c0c2839b1012056c035800d1e860fd488084ab11363c3c4658047022220a48cb802c801b002c1cd880902b601ac6d8804b077a141c2b48549085206748e7802c80170034404815b00d64104006839b1012056c035805b1e6a181c1e883d309ea13ec2e685bd0c3a3d440058f3d036209847a183f509563c3c023811122ba0262130c809001a0e6c02d86271b62012c28383bd0ad2152421f86a48017056c006880900d63d4402d8f350c0e0f5c2d88f35001a0e6c404815b00d60f44375805b1ea209840ad8809035a3c3c006839b00d60f440b483d30b7a173427d804b0a0e0ef40168429001516c679a800d073620240ad806b07a21bac02d84d921d63d6c303808b0f9e2064451920c87af027402580471e863c3c178c3f5095509867a183f504c10036404815b1ea2003479a91371e7a16c40d68111008e1894178805b080e3d0c2ed83d9073601ac87583d71eb61364301862f0f1a227c18788b5052a21cc86581508b6320247a8800d1e6a189402d84071e860f641cd815b00d63c3c2598f551052232c4379056801b016c30382f11012101c7a185db1ea20f640ad826121d63d6c2d8804702221ebc3d884d9001a12a425881511eb20a5415e8f3d0f1a0c3a3d8c15b02222024023839b00d60f5c2e6802d01c6025a3d7c05b0bb608821d6c15b02222024023805b0bb60e441d645b180b6181c40484071e86176c7a883d90b623c3a110c60703e2449c11042f185a20bc456b8f348f5b03a401642f187b220247a884071e86016c0ad90eb1eb6098416a8f3d0c0e0b442ed806b05e23c3c023811121a61364317889f116a21cc29084a9096243a2178c3d910123d4420382f11e8516c683f8f5485e320bc02d426180b6181c0ad8809035a12ac787415b82b647aa12dc25b066209820b0c7010e51056e7a88f270326016c793816102b6202403680651e9218944368f5b09c6180c85483d9080e3d0c2ed800d0c5212c444f8f59116a21cc17841619e4e064c793880902b621b47ad84e303f208a484582d10f5a016c85c83d90c0605843d787b1116a206444f88c50b611eb60ad880903f208a484582d100da18944368f5b1e4e138c02d81b31e1e417c7a184072151056e7938f5103263c9c79a815b23d50c068de90830a49056e404805b00c608a418084071e86176c1ec806f0736181c79b912b1eae056c30e83d71eb6136445e415b80c608a402d88090602101c7a185db07b2181c037815b21aa3c3c0238f51073618841eb862d09b2226c44c88cb119220a43d6919702ba249490a51979012011c02d85db072200940518ee9007a0eb61d691bd095243a68e48f58a1ab018c11488090602101c7a18f5100b60f64417cf55105e220c45085db218b181c316415b80b6018c11488090602101c7a183d91ea201bc1cd81b31e1e043c7aa88271192))) (q (q (ReplayFast.packedGroup 6 0x41ba895d19b007144a60668454825700e403783d9225600e403785ad1eca01241ec809d0736043c80e83f507f63fa480a85fb23e2042410a821302860d647a4825d093a0cec8a1808f82d2046a01cc0390206043a01cc12b0b5a3d940248f07011e08541ac8038811f407480091b320520fa4302808f0b5a3d9402485fb0bf23fa48168729007a46f4413910b0c8e465c798403982560974783901d200246cc81483e90c0a023c2d68f650092043c077820912d601a40839143202a44a401c8fe8a367023c80085ad1eca043c80e91b307ba0f8c7f49015091e056a8d9c5ad1eca01242f78215011e043c7d28069020602748d98f0702560d6404790010b5a3d9480e82b903623c8c0e78f310a0a07142708b92a32f01ac0d8809ca20b012403691d294b317bc109412b811e16b47b28049041e084c2f785f900d2027418b8728811f043c52c9001011e3fa408780950b5a3d94024901d08e2105c2f7821504260d640958fc502063c1c22a81a908622b32095c08f1fd2043c04a85ad1eca407405082b9205a3c8c26984b90206073c783819d2209023e20990290c0a104480a85ad1eca012408785fb042608541ac8399011e0f64077901d02063c1c12e9143007318c408685971136226444e87ab2216204c32384851e6210b408883c11e4612a40ce81c5007204aa2d6c10f203a3e942d6810702064054783803b0486465c80083e32376104c81485dd1b6221ca8ddd01d021e041c80a85ad020607fc12d8fa51e0e090c8cb900107c62ef28cbc069080e1ba485a86a49b6342ec44d91768b5b3fa480e810f0b5a02348cb8fe9203a46ec79184b3021e16b404a80431f4a478c1218f07021240548f78db0a37746ec2d651ef9fd2407479184b317de15842678ac38a7a16922d6c5ad1e6240745619015032647ba561c5ad1e6207fc087901d1f4a0424783825b0486064c56151ef821e040c2388fe903fe3e94783825b08aa090c2188ade8b5b3fa408785ad02063c1a8ebc0430bd247ac15088310f2a08122d6cfa500d6010c2f4810f048644243e190bd0b5a44342188a59820e40522d6d1972039043e80e8fa50b5a40048eb8f65021e00bc0258047008a3fa47918f0707ba12cc12191e2821f296408751eb8966437a8f4c06b22e5475e087804914b347a48d18fc48b5b043c035901d1f4a16b4017804b0092011c0228fe91eca3c8c78384b304862964121912b07ea478a52cc3d923c516b6087901d073601ac52c8f750b5a0f64203840d08163fa481490150bb6181c31686ed11363c1c84680a3229e20947b28f2303ee40ea895d0b5205129660358625215207e41cd806b07b2101c206840b1fd240a480a8631113642344128f271e46457c78345ad80d63e9404c81b12365043e52c8f07008a3cc480e80690136025c1ec81850b5a3dd403188352002138430883c7107612dc26b8fc503663c8c08788b6906b0f640348407081a102c7f49029225640522d6c06914b23c1c022809b119216b4800840d08161a922d6c069119240ac52c8f07008a026c1ec80a31e624074731806509c218241e388351072423445091d72052104c8e986191fd23d9411385e900864434137842d01b616b48a551d780d2189c79a86a5235a3fa252cd01d23ae29628f4c3851f49478e2f49109210a437a52cc069015a3e9404d804b00923fa47b2825b0486465c07b8a58a32f0fbc1fa83dd202a465c81451d7815a475c8f19001080e102c7f4901508aa10c452351e3a03a3cc48eb83c309c2141452551d781ee3e928ead0c310e546ee8dd8fa4a3a718642f791cf8dde089c10a8f5d042547262fd8214a37706cc8d9c3851f8946b60258411013546ae2fd8212a353165c29248378c8e1384096c12d106d468e03581b1012d467630385dd2329466e03791f8a32f42dc8005195a20645ee85d889b0c5545ce02584130135457609d835b0ae2074a8a7c0430bba18b444d908d21764434884842d048246928a4c5dd0c5d44ae303912b2252040c04b8f35113622648469047203a209479181b3035a3f143af8f30a2570114894c6ed1e0d445e02190df040a12a48fa51139e6a3fa222dc05f2241115622a853908b5420e82391070ed6009484151078c22019c82391bb043d43ee33786a4a14309cc30f90a0919309cc46450d586ee0bf240ac89b211a11dc88346ed8bb64352323c06523a5094e35791bd0dda205441640a58682094c32380a4a1f31f543d750f18c46089a877c6290dda205444f50e9847a174a873c4cb07810296052823ea1c310bc883418d8966063429050d5a0fe3c9a3afc0630ebd432e44d8628a193187484a50bfa11a42e644d8630a1472284318508ba11a226c880508385a2060a793c03d1e4d41ce2f290dea0bf05641e35057809617b41de50538516046a828c06d0135412e147811aa08315c40e84f5b899e150c2294f59a15a148e2cb85229eaf0c5417f4633877a0eec2fb84d08c6318cc2d786309eab22643144f518996412a7a4c06f215522f603788bc9e8711e45264f419b5e1522463c8c700153cf679a85db0082226c84690de9e6f181c10f4f358bb618b2793c431220d3c3e2ec86329dd317cc1de4db18b2e2fca46ec0b900592346168870c9197159c0e848c98c3e089a463c8c71e960f6c7a248c787de0f8c7a048c58bb645da460c5d70c55) (ReplayFast.packedGroup 6 0x3b8402f8033010e1e843cf90472216087c1e38263001e0aec81685d91149003e2bf80391dc200cc846915b116e05744648f7500be19e472f8e61042a005402b804f01da3fa478380ef0bb6437c793811f0936003c008425195a205744648f750c2222dc01c8ee100be398c44192051e4600cc04387a1234e42343d588a122b627d481692090bb63fa402b821504260a5415a82c104a20764866425180723b840198e63219e07640868129868204a412881c51e0d482601c8ee115a2220c9028f2300662292866c0150152433410a5205916e00e4770924b022240b42ec88a523e700dc0188fe91e0e028c8674ad180723b8490280391dc22b4415c819b1e452b460c291f31e6248d445b80391dc205744648f7500be014c08882150baa0b5a45bc0391dc201c4798818f116d10962fd8fe9006e2292008d08d00be07c401b85db0022437c88684250aaa11ac3cc880e916f05744648f7500ea400430880391dc201c47988ad120520fb49048003116e138480e520980723b841f6861100be47e69048086910705744648f751e623f14441901c95a305744648f7500ea40040388f31002617bc10a829523f22b447e284d705a643fa568c0130bde01c4798821523f201c403a831715a1232603988c892bf01344af815320e223723e8c1750fa2093a92bc1a70111495601983f723d5494e0278212a4a30ffc318487f8bf621fa927c697202949368d380848f7f179c15380810f7e08128eec0532465445e2f4911695a34004798901d0a0a1384568495f809a477208fd08d00723b84018915b0f52084410a824100ae02dc7f483910bb6437c093811f12be00428adc5d50bf617e48ad8fe8a497014c2fc82c30429492643184e8a48f01441dd52458062484a921c5dd106948de2fd805707811d4e0538752a427424c04247a58c0a0fb401a85dd0f4948263cf910b0c8e407211fc23f0681430e325823ea14700dc0435093a34e428a830c5dd0c02430c41a502b8bba485a0aed02b0756057478380391dc203c49098088a0570eac8159237248640a243fc05723e11e968308084875700e47709237075640a20aed237205200e4770815d0757100480e415da05648dc814860100723b840ae8f650bba0eac7d287a50c5911968308086875700e49098ee082bb1194791804f03ee48241d59001073648dc81480391dc2028c03a802d021a49149019093010e1e7c82385b710fe13640bc815d1e61424e01c8ee100ba017c7988f7502f2424a922c4651e4640ac91b902900723b84077819b0112490e8d388a10f25119602781f724120eac800839b205648dc814860100723b840518075005a0444798805d248202148d388a124863cd43168fe90bb21194816524380723b8402783ab20020e6c0fb8075014600b40888f3100ba482492080850f3e16dc823810d246e40a4076887f04c6136479b81631eea0b4456b487f80ea03b484a82630c4a21fa920c0391dc203ec7d2523d807203f477052098756400401c8ee1006e3fa401a8f650bf6444c80a80331e46028c03a90cf02223cc491e80fd241148f681592370f2640a2904c0391dc222848d38089032e4072889c40300b511962fd84cb05860f040668216875740ac1d58461020a40521d5c0391dc2018481592372052180472f8e6108ca00bc028804d1fd23c8c2ed862d1e7a228425991a707560624043487f9e6e3dd2232d02b246e40a430080391dc2028c90490152482119401a803700663d947f48f230892452c43f901d00e2191c7984465a05600e47708061246e40a4300924108ca118c1e39209202a02b472f8e6122263c8c0cd80870f42423485d923d1fd211248a5916104820d7c43981d31eca15b42fd83c0a22749040519113203948f62ed923ca22700e47708061205648dc8148601034e191c0438f310f3e469c03881111142441c7ba81f9005a0e648895241a412405401c8ee100c220ec41c87a7114249049098086a48348dc81480391dc200d401b80331eca3fa479185fb08920f04265901d10f640b291fc5ed081e016a8e9c05723a53d4602a8f5080b7014402d523da1be44342aa849b247710e4417880ea473179c41a51f78bda47da8dfc60b237d48de7d2838507163f143909030a46b480c79152338bde48c615c8214a18f01ec863522b854648aa917c079216948b62f4910c8813185c204522b8bce0812914c1a7010d489e38f8fc4a447109c27d521f85120bf290ac8271062441c3d380ef0109484e0d3901ca41b00e40d28ee0a41744d410f520988c240aa204c409059d480e01c92031dc148167e281ab2039456e8ad902ca407068480e51f980723b840ca81891f8a0ae479151f7880a0ef28fac625044d47ce01c818f1dc146ce1f2862ca25741fc8864db180d2040c0519106906b00ec12191088b5b2164408412b8bf20852087c04307be36c410240399cc616b47b28049007201bc89588351eea2b5c0878625044e3d7410985f90e5200e408788351eea0c4c56b410f906a3dd47d2912b205200e4095806f0b5a3d94024810f01de083c10a82410b7a089c131912d850244b43184835807220d48d951ef8a6a140a8d9c03900de16b47b28049236608548ddc5bd215146ce7d2803900de44ac2d68f65009204ac08790a90c4a18747ba902b0d4a099c0848bc9233616f4109519b86b2)) (q (ReplayFast.packedGroup 6 0x73c0978139011a450c8995241818a49023c4c3610f11490605d802ca47b0a2416452358a7e115a919c7cf11ad489e3ce885ea42b0e3482d8746a41b1eac21a520985c2454e8a98758a0e71e2c8395205884610d2901c14309a147e63c190729eb30d447ac87448f1315943c451f38bee0ef28cfc84908d5455e1af9156a2d3128408d47898f1240728adc78920e5455e2b387a2a26703240e7825d04ae04e4899514d84ba095c899c5f5042944863278746a1c704ec16450cd893a1402850c0c920f541e606481cea0e712542d54f758abe3dd281dc565118540c6211846aa05b01cc01650298fc21ffa80ec66d211d405646b88430b39400633780cd04b93fa62c4904c9cbf1ccc37382851cbd3f1631091989f4b160c2118f309eeb0a141a886c1024e0ab43fa87f10f36234c0e38749015a193c12e4f658cfe1d6a7acd07905593cc63ad884f08d53c8e0a481d29e0f20644724ee98da213d2770c7cf11c9398e42c84ba9cc31b3c27a4e5fa2ae1d72568c583078a1b9c285849b09d1257e3738758918716142d348bd869a155405a88b7824e071a441c5610b4d21463f288508f8b21a447247af8c420efa3d5c81911ad1e8e06481d48c970bac0ee45af80aa3ba2291c1c51e2912be029820e88bf17bc10844258ace0752206c5e910690eae2f7832b8092084a160c40d11790ade021922b210a46f215ac071207509d6308821e84a3215426041db82260a4a0d0c0732141057607880888253181c02f8f370252435a007c00f1f4904a6142836f007309ac3f087ae801f0eac01c8ee102ba23247ba805f001e3d9401a9241010a1e8485d8129002206847838835248617a481484051fd106860d083ab00723b840ae88c91eea017c0078f65006a490404287a3215a04a403a861d212a136405180ed020a405480e81a70a4506861d580391dc205744648f7500be003c7b28035248202143cf90470f4242ec8468129002201d41cd8e6304c609d41388f37043e3e9481485af106a101488482051e0e40747f48241052a028c92a910d21be3c8c21684a9009a037c06d81c90f8a257a094d00103b605744648f750c220eac01c8ee1001e3d9401a805f1cbe398480e812901de02143d0879f234e42ec823910b11424424102876b043e191c1a6828506de08bc3d887fd05c248ac317902d034240a2094d01d2002076c0ae88c91eea0eac01c8ee1001e3d9401a805f04a204a48149241055f02148d388a122ed04a60ae81db02520eac01c8ee1001e3d944648f751cbe39842078fe92482184401a805f010a1e843cf908d2176411c885910d21be4424102876b043e0f1c211849b095e0d34142836f045e15fc4614251a03a40040ed815d11923dd430883ab00723b840078f65006a017c72f8e61202a48f4042913308be11743d0879f2176411c88582050ed6087c1e3834d050a0dbc11784db0b2e0cac52687cf0a9645320edc00f1eca177481485e7205a068638d90310712489a094c00f1eca057409490290d2a3e9481881a10bce40b438f83871f8906860ae812920523e944648f750c2200e4770805f0756003c7b280350342405407f80850f3e411c10f82792265068634b815c8317161c326412982ba23247ba8611001e3d942ee818b202a04a40078f650bba0eac01c8ee1006a05744648f7500be18b47d2889b113242ec823910904f63cda0c5c00f1eca05744648f7500723b8402f80fd0f4904a61d580391dc2003c7b2803502ba23247ba805f148a021408287a11f4a3c1c85d8834802301d4374400f82ba00e477088b7001e0f64374900107da0f9c9279028801f0044791924b205a00e4770815d11923dd402f800f200222dc3748129205217643038053203a18bc44d908d23b23fa42fd821505721ca2094c05300723b8420292331fd240747e280370356062c8de4011916e003c800815d0c3a425426c80391dc223247ba805f006600447f49203203a021c25990e2802322dc007900102ba187484a84d90dd200e477088c91eea017c2019015203a06848908f590f45003e45b815d11923dd401c8ee11cc6003c81485ef00223c8c019812904a20ad47988425055e0aec15b902d0582084c325811f1fd20e648a181da8c9700e4770803300be20c43d39168858300e4770803300be005402b82c11fd1109609480391dc200447918033001e40a42f788b702ba23247ba805f042a005402b8fe90e3e40b4160d215023d0ad601c8ee100223c8c019815d11923dd4308805f0569094609480391dc200447918033001e40a42f7815d0c2623247ba861103ee017c7318017042a0abc15d82b704a23cc415ac18923f1094601581190d72174c32581db83b20d02094c0391dc200447918033001e40a42f7815d11923dd402f8e631f8a220c0cf80870f421eac0ed8017021a045c10a821303b20a541ac812883b705744648f750c2200e4770805f00223c8c0198fc5033e021c3cf910b078e1364823876b05a2220c45b81bf0305047e25c90728023003c81485ef02ba184c45b80391dc223247ba805f00a648cc10a8fc511060acc15f811100221e7c90691f3010d00460ae88c91eea184401c8ee100be398c823821f04c607640ed83410c96467a007c0391dc22b44128800f1e46014c92582b9205a08542ec8424801f0944568815d11923dd430883930072) (q (ReplayFast.packedGroup 6 0x156c2af8b9ea6ef0a2c016527d8daa1c92934c56907624ddc2664f23a4fa1eca384c27b045e0d542ad865501664dbc3eb881924d11c16384870490a715c41ad8f2310a6074c075917d026a00b29d1c27f17894e7e9cf8276a1d341c48748340a74309f413f8c1aa7370dac9cd539f80e61bba9cec1d503a601348b0539b86d231aa9ccc28d06814e5e1cc839b082d4e561a09071272708e42e9539183ba4e3e03880eca71b01441e050918b1e0dfc9a381dd0df201c4848538b804a060a9c4c27d17a14e1e03682248edb163c1bf876c8e0b1c142e953598ada4d629c2c0b324d311dc934536f8caa4dba9c1c23924454e0633c80e0a6ff0ddc1a0537d8faa4aea9bdc23909f54de61ad8f22a6ef150c22853758286134a9b9c6f50d094dc637a86ff0ba54dbe059824ea6db20643eb50d5851243529b5c35b03a54da61ac820926cf08d412c46858d0a1a242e95133a6a644ca3dfc03f0f7d0b961ef82e4a68310049a0533d882a4cf29b2c60723894be602f92f8a5f70fac97d512387d6448a087c5e9021d46ce30291b2a2fb00548be53498af24d22115c07b04554d8e2ec9300a673179c99c52c986a24b229b0c49d25654b7623a92dca5c3160c96751eb83da4b82040c0330101438e1ad90e288b7100422d51e38086478a39ac04123d5190639a864092bf0dc44af50e586ba439299fc06f267d48b6021922c84eb019c13a42118bf2084292ac55724a94d7e1fb91d8823f010408f527986aa49e23d1c35f0f453c8e2b68f2290ef019443b42178bea085a873c5f721cd46ae02b91aaa58f15cc96350578826415a45fc07b117d1da602b8768a6bb16242d3535b83aa4b8c06d535983a60754051909a92bf16044af53578dea1bfc32e53558b0e0de432645a38ac6122c2d1535381924a2a9a8c0cb25794d3e345934d8efe03829a5cd5f0a914d262849062a68f163c1bf864c8a67108c2aa8532a4071b5c901534582da0ddc17c50e58da212aa816c277014640b23a8c337065a19bc12e46758ae20752225c6750ea110fe37b90e484ab0dfc2c780e10c9a1a1c8724217809e095410b431f887e112c2a442e5806e176c45286050bb645dc01b889b1132423488590df0a1a4c12171c2e5063e0b8a115c625212a163411581dc863b0c7418d880ea5ab15fc24d92d509d54d0e01a85dd11493cde02f8f36a683176c83f91d8a67f102c9925117a11a42ec88b50e780aa439a1e7c413079d4cf62479050a67701ac08881ad03054ce61538204a24f449c10f53378bb60fd445150858bd2010c8425335808617a4884513f804644fa842d10d210a4422981c40f26054cce3d38088a663017c451532f885a4cb62ed910ca657100c994c44702b54c9e02785f504aa084a992c109008a026a991c5e9008644c68989108a6430654044531f8c164bf298ec55f06ae1d1a8fac07b23e94c6e8f28502a5e7490c9798280a3f7099c8fd91bea633091c14053158df213fa206c0430bd24c5420652ff8be6012c20892fea62f0f7c4625315a10a4432964c12525914c4e2038010a6231de427a46ed8c0a0f94376530f85462eea986c6c909e94c2e36486b8a40f017c90391bea247018489182f4a6132444284890c8f4b01843d2530780ce228a982c061078d4c0e2f992fea603180c31752ff888e0ef297ec3f10dd94bee03092f98356021a66fc75519bd4bde2e386768b771e542dd418985aa2f5a040c05d03120202157c0610bae0fb415752f5915e42f488652f3a1761fa2978c05f237d4bbe30c8226a24b099c305805f0502449410f5135a26a0212976d17b10e51b662b5835d0db104b626f812d23a1084615d82108cbb197433385d2a5d717cc2f884cca5d3163438081810a054b9e3c283630ae64b1c84786c925b54b962b680ab0146152419981d4a5c741ec02692a6a5c307940f58a0ea5bf05e40bf802ca5bb153c93452db8cca196c2e952cf845e4b3a96cc3770b1a06040ee52d7a0f615cc1b181d3009a0f048a8866507a54b5623492d38f32219a968c58d02de0772967c27b259b0dcc33f903ca59703440eb52c98aae1b043a4911925894b1e1b184f4a58b126c28684bea4ef15cc93b52a78ae64a9a95dc34704f24aea961c57306c61e1427a52c18ae60d8c3c2908ea55715cc955437d86fa4afe37c858b0c994af609e91eca5170d6c945486f8a9e405443752bb845e093a95cc49b10114ade3c192b18d164ac295ac4331f614ace09e84cea5630df42d852af8ace4162956c8e10eb14aae09d92a6a553032c83d52a786c6074a952c67f04d54a8e06581d0a5431e2c2d3529f8ee6485294ec7f90fd94a6e33f903f0eb94a6605681ce910308bc13d8880a52f1b041565295894a046a949c07304494a4605a824ea51f098445f82faa4c7498c469528d8b0e169a945c13b039d4a262fa821290a309ac428846aa50f1ad41eb52858bea0842941c6fb0c9916d624585630b694a062b088c2a4ff04740e7527d8fb609aa93dc66b0ea149e632a855b0e9149de1b1908ea4eb161c3c085a6a4e7156c437527186c640ca937c7170a0949b63608f58a4d7047425e5269884610e2933c7871dd149962b387810b0e12542d4526390b212fa111c22322dd4986334865f0ba5497e1b68758a4bb239492dc84324b311d42ce525586a21b043a2524f8f8a13b2899c35f0192) (ReplayFast.packedGroup 6 0x153c54d4a3183da079451854f983da079451354f784c207729cac359272953d64ad827912ad4eae02693aaa9e73fb480483ed1d99037e00c80dea9e317cc1dc538d8be64e32a77c433187153b61a4834706962d72a75c06f0092026aa74c04927ad539e0b78500a9cb01c4039942294b729ac13c8a5a93330d1c1a58998a947528c26754db86b64dde83893770681535ea6d94d68ceb032c33a54e39f3e3bac1248f38a9c303cc9034cf78aa2153c2a68cf6a9bf14dc08d54dd8616290aa6bd4d7147d536e13f827d177153662bc84e8a71700749c554d784f228f2a6ac56d0f45534e00f801302a51ede2b587b6a9a346ac942918508a9533e84c81bea99b41d43a354cba30a12bc0e753618ada4d82a64c5f90db5531e08b8340a98b2fac1838bdea98715b426754c186fe1ce41b19071284952fe06782f38272073a08bc2f3022d510e00a94428fbf06c40ee46cd8092025a294c673069f1b342554117822e092a149c1e11765092e35b829280730a141a781c1045e0dbc13580390fba1f7c29487b50fa61ff40e3824b05420b82a3dc58328f522de1a788b6a9574a9c09794aa916f156445b54bd8ad61332a5dc5f10db552b62b8813929594116822895ea9730d2c183925520b7416c88754b782e652d603481bc853301140da429783820a5c14c81c6a9070354650516f86e245ba090c121290552ce056907aa9630d1415654af80a6095aa56c0d103a152ae97187aca95305b40dc54a786961d1aa52d07b25c64582a51c05122c1528637984a309fd527e74f8ea107d23a72a4ec6f30dfa498288ac6212229526e09292c4a93308bc13d943ca92f08bc1a68790a8f719fca3d549586a21d22a49c015004a0542a48d2a725c6054214fc7d30f220a7c126444b86c2112a986c3612619523e012801f01d901661db8058a91b0c24170548b8cda5184255515586e245bc373815922a95226a4480f901fe39e2a44cf0101e63b42a43c86115a152163608557024a3d628b7c58122dd520e0928ba6a903004c1e0547f8d7a2252a14d4290cb151f6380872a9cc315ac730547b884611dc235547982b2504aa3bc28f05f951d61b4836d19b119c62b78670a8e71b3c39346718ce251c636684a6a1f3185c2e950c3865e0bf23dbc6cf094d0a66150829921f2092a14bc34d052d0a7614e824a86470c1c66c427184e2430a14bc7b30f6e05d43ea8323052e092aa09c3710dce45544af534582da504c9a2506f846a41bc12c804f28df17bc10a546d845a1e4294bc127252d51ae2af812724d951a60ba822d04b9519e0b28292a393015c8e4546580d203b2a31c017003e025aa30c25d04b2517e027812a90fb21f489f4ee986ba3ba2a2ec05321f9516e3bd868aa8b30d1c127545780260532a2ac2c900a60b1aa29c01d0026036aa28c04b08a9494e09d92532515513e1d0843aa12f1dcc6294223893a0ec484b417d82fa088aa26c1fb03f209da8b7c6e70eb909be137916ea89711c4352544982fa05dc01653998e764e62988c35d0da24c42a23c58f277951161bf93bca887004c07650c38152430aa12c57324ee509432180e0a59715c41ad92caa8831f142744f5586ee3d52941c5810dce257c286849b02b2493a0a4c6d70ada0522929d43f24a60b121bcc379250550fe16285f9059150f61b9867f0b0611dc2118850a2f30d5412791790e914dfe144937ea87704749534149829240e2a1cc2c70bea4e9a94dc583253550de1179430a86b0604a11452d8afe212443084ed88d614b427654338c7a1cb2a18c35524f245e49b75413a8260bf2a17c6870ecd50b62a2853b099d50ae33f84771f493cc62c18f30a85322ac44e542782e2088aa12c737268e03842c7861b02a91b2e25186f30d960a32a11c28905f1508603881dca83f0d640a280cf039d5076466941b91b6257aa0cc11b0a7a0772a0bc045012d50560228098a827188c0398226a8230acc1a0540f8ff21eca171c7fd05c5503603690f0a81701b4377540989623ec282ec37b20b94da63349368a0c714348314f558e02060417e46e58dc21b944498f54a80f2b4c1858beaa0ab163c070934703ba19e436e815720a950161a58744a8071b44961540186ba1b448728665274d4ffe1ae93fd8f0a49ea9fdc349068e2d6a9fcc67921f54fde2c18758a7eb0cd49de53f382de06e29f8c6d702860b2a9f5c78527d54fbe31e841ea7db193c12753eb8cda43929f4c66f04b50956070868304a905568338154a7cf0cdc12f53e58cf21b743b64f658b063d929e1c37f0b1e4f0a9f1c06900e206da9f0c14305164f429efc1fd26ed1a2e34580e0a243233c89052358a6a48d29eec73d04720d029edc35904121b5416353d98c7a1ca2006c16b00194f5e034809a9e4708bc79153d58daa0b2a9e9c50b20c54f460b2916888f711ec1e28468a79f12748c853cd815a43729e5c28b20b91eb607587aca793081c09f82caa78f3dc479682d31f794f1693987ab27094b2e0a292caa7874ef494553c1890e43ea9dfc20722954ef60519390a7770d64334820904bd4ee62c7904c8aeb15d42a453b781524e429dac135028a00b29d9c77f27631bec9a353afa356134a9c2c55b0caa4e129d6c4b91e7942469a386fb212143a619d833121d14eae098802ca75307748358182851b0a3435c53a7858e0b240298212a74b))))) (q (q (q (ReplayFast.packedGroup 6 0x39041878807100a42ec82385b709ae057c7b88003220a48ac005431f852a0854aa743018c7611141de40838c761c6438a8fc30602020c1ec831f077a101475483cf1f720f8c7de8445891e4f5a202c3d907fa0fac7de8fb922261a5c13090c7080a3bb47c08fc91e563d9c01894fc863f3f0c009804b1d520ff41f58fbd216e3ee2041c3010e321c4438a8fcb1f8618ec0418ea908261d8418f84451e5601ac82b842d0826012c8b9809d091e06147de85970a4a12144098870888b1c5438c830101063aa41e78fb90c763f0c3888fcb08261d8402583990c2a01a404e8185106e18443048f671f9207e4a05937321e10c7e38a87190602020c75483cf1f7218ec7e187111f96104c3b0804b01de41447b38611063e3cac41b8185088301a404c431f81de0c0438a8719010647a475440838e2a1c647e184451e56065c02e84411dda00c418f808301e63e0218fc7150e323f0c2228f2b063e3ee4270879f221616e43238f670c1223247e4444188821c5438c83011f861114795831f1f72065c3888fcb0c7618f43b08521266621d2220c7150e320c0491f80fd1f79101677680f508090c7e38a8719063e10162048fbc863f1c5430a87110e3218ec1808445080a01f47e18f2b032e1d8c8fb84710f4247c4701831f08822bf4264431f860218ec20287150e221c6403e84451f863cac0cb876323e218548fb87a1098a15a470187a7063e2bf627c91988f4f18ec30a84571f8a42d421386f3227d1e8603e8fc31e56065c3b191f10ad240e48cc47639f96015402b82cb03763c4c79f82a715f91d8625484b523e20154789444586021c6438a84451f721014130444586021c6438887151f963f0c31d8445095212d478980550c7a47c2222c7150e3201841808fc3088a21d43d381a71f623bb491f8fbd01fa0222222c7150e320eb47b383010e321c547e1913d0f421e7c85d904722161114776923f1f7a069c8d444458b721364030807d06020e6438c87151c063f0c31d8f81237e1dac13a8fc905a2098c038868f0b9e3f1c3b1876104063cfc0d381f70a4a10fc2cb86491f7a103c43f815b099211140df93a8a27b018489e51e38062484289ec1a70a4a165c7de923f1dda3ec601880f101050c0638c871506023aa47c080fb1f6114860cb84e10a413ec638a87191f623f0c3888fcb06023aa49af88310f4e00dcaa88f291ece021402e83ad1e553ca602f808486031c5438c8f810e321c547e195611f7a165c18045b98c2244f2180c7150e221c647e194091f963ec42f295512ac23ef41808eed08620ea4415881301f21212180c7150e3255847de95510e223ec47e180450b723f1c7e593271e7e010c8de88310f2a209c82383011ece1a3c7e48461237e3ee403182c109fa3ca2180c3ad1e56165c0c983008b731c5438c95611f7a55443888fcb1f6217947e19409085e0ea4415882d115622ecab186590b721b1c14a91e328de3cfa8f1c7150e221c647e194091f6255448f19563848209141d58f3eaac3554438c87110e2a3f2c7d885e5082a1a7434b8fc71f92557c776955d82125572aafc433007a4bd4900555d808a4f5aaa8c7190e2a3ec47e1861507b25542aadcfb907ba3ec27d5cfb307ba3eaa799cfd907ba3fc2794cf331e563ca4021922aaab30f1475f555786fe0772565c30b159555567fd826115ae3cbc1698f72a81350247e5555187ba0fdcaa85553a0ea497aaa8cea9077e3ee2753ce9b07ba3a72752cea507ba3a9a817c3e11e893fae7f5902e875f42f41d7554f801640641518fbcaa9b22fc3808ad6860312c41805457803e515a7f5d01f09623faa7f0cfe11fca1d047ee4ed99daa3b743a08ed8aa97158426695498a7a169a7a3cf4f07ba3d1aa91c561207151e61429478aa3f154c2a68a352a46547caa3c66b0f6d5516183838caa87185c8cc55418f0a112a3dbc7850f6d54fe31c8416a4c749543609262aa7b01cc977542586c65092959c56d25654bee01a92fa8a530d8429453d182664f429d2c55127493d961b98f64a67315849ae403f807e4ce216bc06705ad420e0389082a05b51348164e5f86e2397a90ec07124394a3e03c928eaa771c0427f4c6f86da0dac1b48c6eaa230e6c0fc9510aa735464a798eaf07e23b4aa9bcf5105894ebe0a186d7275e4fc2a9ad53519d2142467155358a1e145468349c793ce272428489c6a7e30c5c9f849e78a1e14544f3408f8262023aa99c6250ba554c602883bca71b113c9c6552f903a0e32a96d5192a373abca8d8ed2aa5716f41ea45438a8614e4268552980be468206dc025002e036a0a6c115029923b60f681eb11d94efe1ac8259277e0972a93c57307a5543e039950eaa4b02a41a055238aa2154c51c5521828606ea830c3ff20c1547e2a9854f146554769da81d2aa3354647ed83e11fe5546e1ef8ebeaa330fb41fc8fceaa2f17d433b551590fe1152047c4a5011d544e13e8c14aa23189432e550fa52643c490f550d8a9e153454b550b82b60ee43a785f7059554262be886ea2a754041dd42e7a2a60b9aa83d507164e144468355078a2e1424596550594c609e453955038aa6153c2a68b9a93ab153c2a689d4aa030d6c0a28051039d53fe1ad93df05920b1c0fb93b4a9fb065c903432b8caa08bc8bc40c7818e00b2145c5f50655023e145808ea5ef16f497b54fb8aa2) (ReplayFast.packedGroup 6 0xe642fd91131c86389c3238d9b1d0e01c401880331ac2457c6bf4e958c3a389a746c3f71c853a1e6e6805f1bc60cfc19c82771ca646fc3e691a700e2478c04291c71ac139e612086110bf6017c6f1861d1ca639e46b091131c6e03fc8fd4e798c221874729824100be378c07991fa997b1cf439d839b21f12bf601880331a992b26219910c958f37246e28dc72656373a51ec3f92145250e721908d26bd22ee72183ed1a7d22be4578d3f1c4a0f8470748af915e34dc1f58e08915f0f741fb8d3890fb21f470783f11c6922b66fb83e91be51e866e18dfd0f4246fa43ec3f507f6382a43acdf1070a376a438c6fd09fd20d641a83e507e2382241ace1f07be382a409cdf3070a3772405c80b07be0fa4707480b9c4a0fd4704480780b60972402d2ff1cb91f9e14087e70fd6411c44e82750c5617646e947bf9bf20e146f147a78a820ce40ee47a19be6019c6e1479f9b92019c70f47618c3a1a32045d04706720cf46e08dd90c0e1d7c6c78631113642343b082fb1bd60b54045876b043a377439c8de10f3e376c2039313197a19fc6f3479f8002012417890b3237a35cc2548de905861d8e0d691668ec3411c6ec8631113642343af8d8f22161cf42a385410a7607dc6f087611bba0e6c3108261222a184420585f50bf2376c6ef8de50bbe37a23b0cdd90ebe363c199853b0e7209d43b585b904c60b4426c85cf2676379c6b9867f08c220946ef8ddb020e10440e986ad952a07845cc46118e7a1cec0fb83990bf6174a2efc5df096210bc1d4452584c61a3228ec39b0e7a1cec0fb851d0ba617fc30e8f350f263852290ce5b2432384a28ec5f50bf214743038f0f1ba514768e289f51cb913e630286071b8d13ce71492ff1c3d135e72292ff1c6913162ed85d91c2d127e8249334890b019c1ea444f848a4422222c44507be0fa477944459dde0fd477c443daa921342213c5f72a4510163ba925e87ab181c89343bf86ba15949334301806e178486f423d8576517a0ddc06b008e14720afc15f084e3b2a041d0ff0ed5018e1ec863b0e22185438a80030036004c00c806300aa012c041954d044e1bbc21e93710d3a1a5c11e922309f6150c3a540838e2a020c001806300aa012c20287110e32015c1658051005e004c30a83d903761a7434b825b06020efc1ea8ee71dc63a8c151824517750f561ea83eb00c240947d08f1f1e0a03cc3df43d59f2e3db477e94e1200906ee20282cb07b210f41e1826107aa06ec3808ac71592553caaa83fd1dce0a8c74a443d887a11147fd83e7202511161f583fd1fe110f676e8ed107c63b2a202c4051dba068c74344058356067c78f43bf9d2a3d8c1f58f4e80c7000c009861507b21c5403190a9075f0efc7f88fd307de3fea031c00300c601141ec869d0092096c3888719008e0b2c269801301061c5418083af079e101415082a31e4910165ee8bbb048a3faa1e7cfa11f2e0f747c743018c2a42a2031c61507b2000c009871502be10148548426800718ec30a87150006018c1e787110602101420484279fa60fdc7fd44058e2a102476543cf879e3aec76e83ef1da10f3e1e783fd07ee3f621e7cfe507e6404a031c7150c2a1c4431d808300060c041ec83bd00c63b747fd90c704c23dcc7978195084e101423883ce884f111c227868f20263c147d0902301ea00c4903406387b218ec1de87150c2a1c4404180030602018c1fe81ab080a111c227868f1fe23e6ca448f01202e431c01892071ee1101631d91f1077a15a438c8715080a48fc34b848f087a109c7cb90031dfa4014018824701e6481c7b683ad147a284412d952128dd109e31d86151f8a42d437984f309f221f2202cff1079f004435340638e2a3b2c38a90c71d2e098474680630c760ef475183cf088e202c347866f1cf25224772928923f6090c74a43cf8e2a004420486a686030f640af839923e20ef4254842d06020f8c1f58ee71da248fc98186971cf23b8c7518ee5048e177c31f8659115a22c445d8795106a3a540fb946f04260a541ac86c704ba1ab49c9430182be3b7472783e700c2404c91f93030d2e123c782901f1f42408c12380f3147a47ec12d8f7300e6474a0afc15f1dba0f847f2415f87ba0fac75d400381061c54001830102be0f741c28f8e877f0efc7f283db20250efe1e183e31e650ebe7a38f628603000c30a83d90e2a0c041df83d91fa63fec1f7955d1e650c0600187110e2a0c047e98ffb200e3bf42f283ef096200f4799869d0d2e3e5c8019005240210cc1d788ae860318541ec83be8007000c0418715070a0c0218fc963060e2582180c3cf1f2d000e041871500060c041f1923f070a3e6a180c0830e2a057e1c28fa080071c5430a863b07b20ef40018f050602057c1cc8fa1080a3dcc033831f0d1e19bc81183ab23f6090c7b1431f8e2a404c1ec863b077a47c42b4839908ae14fc21385a3063d10160fc806d281643c437a93570d0a1a9a18fc63b0c2a11e41e28c0712f61bcc2e9415fa5fe4cf434b8fa1203e3dcc811824700ce47ea001c3d907c6057c001430181de4f5a0afc63b077a47c42b483990c2a1c64388871500d645cc04e848f26a206b4780831f1e3622e42a181c5093e115c32e866f275e250a001c0830e32185438a83011e5a0664270800305a2502c9e340038e2a1c4438c863b063e3cb480c808300ca)) (q (ReplayFast.packedGroup 6 0x150429d85451c2220b42668e5509622fbc20e818d111a17942808d9b09c22ffa446cdf91caa0ccc19e8d7f10cb0b241528bdc905b3a3409581a90e761cdc2fc924b285a1b6c14a82bb105920de15d942d0db520b67088d7f1bf212cc3fb8e570e1e20b23fbc1a309be1fdc096482d9bf20e2472c45e580d60124199853b035a1b3487e810903a906362f281a90ec635fc39a882d215a20dc6cd84e103191d8e45282b90ec617d444684ae906f012403581b12346124c04e4199833220da095c1a902563a5c79a8fb91c1e37dc7268d210bb2181439789f511362264450908d208e442c8d38ee510ca35f469f8fc31b960eb43d34fc380ce1d7c11085b91b320b4426c933a9f733a347214f359d2e04ac79a48658c0a00dc8ef8195260a443424d857f084615544324fb1a08e1cf439d873912d62fdc2e986230c36371470a867f04e93cd66fb8e4d1c921c3c72783871bc13a5e0958e8d0786390c72686050e2639247078e4303523a5c9d68d7d035214ec39b854524960ae42668e491e1f2fd45f786c117b13a5e7078e430bb606a429d85450926107405084cd1c921d8c74b8d7c8ec7012415c81b328c60542095ce8d078604ac79a8e430ec6107274bd07f023d1b0e2ed86af0c52226c84691451d2e437c1d486c31e1e350a79ac60d1d1a06a47218e0f0bb63cd46cc91c310ed3cd67078e8d1c8604ac0d4854107861b742a284ff0c1a1ce479a8bf717e2226437390470ed62f941758dca8257183436e8e8d07860e4c0d485410a8a383c72184ff1bee176c44786291b96226c44c908d221621dc6cc80770256390c314889b0dba1ce44b28bf717e21b7c39588950d3e1a64722863f1c8d04ae0d4833f066614ec2438493083a1b3402481ad03a635f408f8e490bf204ac109872b0d3e4efa231c46310113e6e5fb84911819223e033888e8ec7012470785db0c1a06a429d854501421334724862911362264846910b1dca21dc6be8d9905721d8a452c0532461069601b81a511493a3631e8e8c9ee7399c9258d829edb36049258e5c9e9f386400784331ad13cbe70e8e4f23b239c2746c5ef03521cf439d81f712d63b4220ac5ef0e7a1cec02484150756223404d8635227d223619f83331e5d1d8631c85d283533d3c7b686110c2a18648e4829507b221fc74687610a820ce419e85451ec647740a182fb09fe3dcc0d48d4907d639320d4c88d1a7e34d469884df03520b54586488d87d637dc6e581a511193dce69c8e2f1c4a371c6f98f71834e22327b6ce8d0ec222ba7b3c5470a76114c99384509ec714ec2a286d709a13d3e7a78e8d0ec2350471383eb11753d3e3b08e8d147a3d1e77e8d38947b0fb451e4f3fa1e647ac51081df146d3cce88f8d3b07da387a797c10904b93b4631a85d29d1b01a402483d90136041c1ec8049013a1d8429d85451cf24724901887e9cf339e47468e2507b638d2746c3ef07ba387a73cce091c160f8c707476187b21d8476894eb020e0f6474687611da23a1c43e83d90ec23b44a75833f066639e2743d4eb1e560cfc1998e111cf346ac800815a8ec33a3479587611c222b1e79581f70bf63c6c6e68e7923551d8674683d907fe10043b083c303ee383c8d585fb0c22056c1208f1b0bfe18742168ac71c8e18442ff862b00be056c21691ab0482226c44c88a9208e476c1e18e8726563912563cac71ba218fca1488c08ec33a341e183d91c1e472443f86d70ec13b467468d370bf60f648d58f2b1a820cfc1998ed11a764cac4034e8d9d1a0fe41ec83f507e23cbc69f4bc79a8a34c419f833904ee2f1c6994f2fa9d6041c71a4e8d9e563a346a083d929d6041c71b8f2d87de390a795c1f70bde32f25e3c267178d28f62008e24832b01740ca8a3c85d337a43188de105d2226a792c62500f610848544f1f806e438278dc73d0e760e6ca994f138356390a787c651000a2252139c61f0e7a1ce4139868c9e0b06ac8fe42f78e761ce431182f70e193c066e5839b07f21cf42a385410a7607dc7808dd5222a17e46e990bf26bd3c061fc85db006e1cec39b860326020bc444d8d71211a0ae474b91bd095253246e947939b9603fc1ff86110c3a37443c988a1234e495a77ec3e91a7d3b9e32883a89dcb0f7c08f4ee39a763b461fd8d3e9d5318ac92887609d2f176c1fc91de9d0f377c8df8e3b0022387a3b0c5d70bb2397471e932b1c59132e39e87390ec1116e303805f1bb600dc2ed82171bd218bc2ed889b114242348d391df023e28f42548d73030a014c15c81510222063c6c742178bb61cec39b82bb0bf21b6c25490df20fa4312003c0071bba483c6f490930bf61cec39b82bb0db6132c6b9845b1bc1001e30888992216001c6f3861d0c3637746f582f51bc1001e79b826301fa001c6ef40fd9142469c44c860701fa03bc10b80f11aa9085e88585fb2226028c6f08ddd0c8e441c0388d8e81fb02240d38de0800f22848d3889b115217ec1cc805f0c0e07c439e85470a8214ec0fb80fd0ed209047438085000e00c40198d551ae6085c6f285d70c7e118432c88951bba10b488a90e71bd61abc6f44e8781de03d46aa80a308c2377403a80ec81fb0ae46b9803301fa02126cfc62d1ea63ca241cd10b0bf6359488981050146391c71591070c8e01c46cf47cd9b9a017c6f18e53237e1f348d391e31ac2013c41c860b03ee) (q (ReplayFast.packedGroup 6 0x1ce41048dd70eaa2fdc205872b1e0234c2104c73904ce3cdc5ea8bc90eaa102c6a54005808206a439e833f0a8e1cec2a083390a761ce40fb8e1f1c160e6c7958e37074a001471c85f524c23c6c88a8ddf0bfe18746e482771c7e38ec133921917aa2f2444c83c9208e2f3c373821c800b010470f8f2b0c9e1a941d281f70e761cf40208e1f073618742e982091e5638dc20b81a90c62226c002860711923722002ce3d1c16423471b85db072214ec39b85451c6a13348de84b1000a0ea46018bdd0ca251fa20bc0411c3e3cac71b839b1c161cf439d81f70bf2492c2e98d7b0bfe0bc471a43a59c16010470f8f2b1c6e176c7b381a903ee12e46ae84c51c720e94846889b082e38f42fc8f1b26ca372220bc6bb082d131639e87372a2d12e602782130bf24c9c71c8f67082f38f4705853b0e6e151471a84cd09622fe45e086551805063631e89c0825701a4024853b0206452c82c86cc808304ac0d4873d0e720104705818d1aee492c7468e110c0a1314316889d0fd6376c0808875114a0ae42de84af04820a0413184610d1a385210fc3851be1063609580411c160ccc29d811d043e384c9938d5903ae063439b86911c3a105c3b981c51691105e39c81c51695087e08e812b00823d9c0d4873d0e761cdc39c81f70c9e3a3470886050bae18b444c821f12d62fd45f68655177a1a9420b8fb1227238640d28dc4882f06a429d87370a8a17e410484d51e1e385a10fce8d0b9d06968859047072607c43b585b90dc61b9c4498c0f0ca22ff20c6c4611c2901060958f6703521cf439d81f7034a01042f7818d085e20b45f6418d808217bc0c6811d025606a40fb821f285a1cec39b86db0e221c7c14a8e351c7e37d425987f6843f047439e873b0a76151426a8e3d102a12e44ba8760808306940c68041023a04ac7b381a90a76151410f85f909aa105c30284dd275a38f226ed0e120fa231220bce371caa10bc25c8bf8843f06942f0818d008204ac0d4821f0c0a18b479e889b096642348708e34843f06942f0864f031a01040958f67078606a439e833f0e760ccc71b842f17da25bc886841b104e20ac02488ab042609048ed8e53227209746d88dcc834b063409581a903ee069471c85f5043e38dc3028f3d096638d210fc73d0e7613720d2c18d023a04ac1e181a90e7a1cec0fb942d034a17e420b86ed09662fbc4ba821e8ddb1cf439d8e4309bb18d431e896b0ba5105e2a385410a76151430282f10dda0e9e7229327269506960c6811d285a04ac1e181a9034a189c20b8bef096612e472441a5831a0474a16812b1ece0f0c0d481a510ca12e45f78975082e0e9c39e873b03ee4c9c2fa87611ac1069608e83330a7602b421881d717f22d0425c8127024639545ed8acd062e13720c6c53b0a8a063492584cd0349219672e93271acd20b64b78760902b2fbc2588e34834b06940c6812b249638f41e181a91c6a12c45f784198c7a105a1d2c03d159106960c6924b083210bc21881a5074e4c9c1d243a78bde1cf439d81f71cba0e9c2e986130dcb118472d43a792ea12c472243a58d1e0c3e2308d64834b10c421781a9061e173c5f783a5074e1b940d28d611a52018498b88a1102a49320d2d3271bf639440d28d428dcb150419c85e5837607722e7c12b0786105a187d24b02560f0c0d48737114a0ae42fa830f1cb913766ff896f0e7a1cec19c833d03ee17bc2e986190c2a0bec6e98e6d05aa2f9a20cc12b1ece25bc0d48bed07861cf439d81f7082e17bc3b0418d82563d9c1e181a91af613745f6942d031a2fe46be8419096202846c244dd885e10c426dcd81264e35320c6cd7d02560f0c0d483330e6e0cf40fb942d031a17e42f7943f1b0a0c3e20b8f0e831b0f0c39e873b0a8215140c684ff1b0e137c4bc8bf1043f54fc2e9418d9af61cf439d84611b06186c2e9896b0c7a4e5a095c1a90e761cdc39c812b031a181426d85f9249650b436d8295057613742ed82e522020bc444c889f1aea34ac823910b21a201243238d6d061e361c1d68d7100ce088410f85b905a2098c26c85cf1b0619fc7cd850918090c3e30286471ada01ac1e183930e7a1cec2a087390a8a1b7426f888f09fe25e45f88c0912ee35c42499139012e360c0c2867b0dca0c3a26ec4db0bf21cec39b924b285a1b6c15d887489b70634302812b1d1a0f0c0d4873b0a761cdc39c854503ee133426284db1c2e18bc44c889f221643443238d9309ba12d46bb85e5083a34dc78782f5260a0a5415c8e1909b214346f88fb1061e16f446844dd9c2e151429d84cd03520ccc19e8bef083a17946bb84dd10ca37c226ec1b1033a2b3a26dc12b0a8a14ec266818d0c0a3a341e181a905ca136c26e8bef083a01243b1882d10f6226c44c82f1211a442c8de8647007a35b46a68109234520b6302882c89bb12c42598d470ec6361226dc18d02560b942a2853b099a18140d484db096212cc6a38d850bca44046d088992216191a26dc18d098a04ac2a2853b099a181474683c303520ccc39b833d17de25c4601841d0092136c2f282c9042a2f742fa84dd105b0bc46c244dd8c0a0e4c43d86bd113622641788893211a3b9c6c044db8e72301439b8c030c0a0f0c39785410a8a14045ff84df09c2137426d8da11a3627d444d872d211a1dbc1d4855b08461f1c46f925e831b04ac74683c30352) (ReplayFast.packedGroup 6 0x7dc352861d0ba617e40868dd31b9613342588bf8823f094c2ef410d8c0e18742eb873d0e7218b444d908d21c2000429283d4816f00142388f67035234dc217842117d9013e08180a32296025c016812f03a500f632780098cf2512c002c041000a0024327803d009e02dc1d48e26816f3cac20a8d38809f00f4020804f1d1a389a03dc5ff0c26185430c8e2b1c5e371c31f86af03e2224a027cf2b007a02dc7298e11006e001400485e1073606a419f833903ee378caaf8d61009e047c09191f50c4a2b5c03d8f1b205a425416885f9021a13640bd8e551b36390c02e816323ce4d7a091cdf91bc6394c6e6860b04ce3c4c45a411f807a3cac6f180b71ca6384415c82091caa373402f91bf12861f2205bc03d1e563844002800907361cf439d853b0e6e15140fb861d0ba617e434c8e55099a390c72c84b10e82300a01ec00500821cdc39c811f016e382470a8699002200f470e40b7823e00140918041035214ec2a282171c563894318889b211a20946bc924b1c5a13342588bef0e6e1ce434c80b6842f1cf439d81f70736085c6a2861d0ba600442fc84910d32352c6a3853b0e6e1ce42a284cd051634fa091c11f0c4e00140048041035201f40918e2b047a0ae4716853b0e6e1514712841d099a12c467187410d3238ca11ec0411c5637cc34c8ddd070e38ca091c11f000a00242eb8123057208f473382ed1ba2181c17442ed95ae0bb4734860305d34d04723423d8e7a1ce430e868d04c608240d48f01032b017c1ea41238736047c00281a90e7a1cec0fb81230bfe181c30185d30bf20ba4180908d0c6222848d3823d1bee372c7268195075a3662180c1a921710ba601b82e8824700240d4812304a7423444d91c482470e6c00485d703521cf439d87370e7207dc091862d1142469c11e8e470c3a174c00885f90d3212448c68f2e847b06a49af8f0508b5048e1cd873d0e7607dc6f38de10c3a4d7c2e985f91bd1047e00280090bae06a4300811f024608f41298ddb1a66376401b83010c5a423445091a71bc24d0441292f91bd207dc2fc924b082d116e6f88df71bfe20949258d74860318042eb81a92195094e11e812304a50ae639d87370bf2492c41b4253835234cc104845b1b8108f60208ddc8247010410b8ddc823f00140918217000a048c1cd8601001219e42eb81a9067e0ce40fb811f1a6e18b444c889f1142411c2db90ad234e08446e291f50c4a2b5c03d8f1b04120b4484a85f91be2136470b8e0f23fe06ac6bb815d236a014c6ac8d93022240b2108c2671e6d08262a085450c4a2b5c03d913705da140c84a411f800a048c30080090bae193c0d4955f04a6047c694823d1a8e41fc1c88601035234fc25891bd0d8600046a488a3244a34c208fc1a90bae557c32787370e7200dc90c889b113a42343f5932d041206a419f833304ba08446b3811f1a9a0ae42574253800a00240d485d72abe048c90c889b113222848469047234e0c0425c8d291aae00dc0ca932d1a9e094c131826723ea354a129c079006e1804004864f035207dc79b8d530c4a2b5c78d83ad212a0b442fc8f4f1abe13641298d66860306a490c889b211a00140048301070a34d225cc1a92432226c84684b91a7e20942588d2b2496351a26ac26304ce47d469844b98e721cdc0d480050012486444e87eb1136423401b932d0413041407d8208882f3c6c6b8440b8cf219fc8dc8277179108265278a510caa19fc14041238c0200242eb804103523824aaf8d5b2432226c84681231a72082411e8e2d26823892091c041024608261c28df28247010470481a90a7615140508e2d023e35e42668762801301041048e091c52002469c87370e72041c34f94e9016f38cc01ec491231900269938d5b0d3a389c6ee81a901e6002490c86931c5500be8978f288013176c9938d5b007a06a444d88a1211a1ea48d3802f21be0574042824109520614004805d016e36540e1812328ba35e2104c1a90e7a1cec0fb839b1e5608247088e51264e17d46b08f1b0ba6378c01e8dcd0bfe18747298267074a0ea610b8d40874b03cc02f920b1e5108261cd873d0e7614ec39b87390a8a07dc104861d0ba617d42fc86991c263974732801109223914266828b8962300c60287711801087684591bc842f102c08394ea84130e94104821d1bca085c83e802e843b06a410e8e5b264e0a2c2628d651a8a121c24780f3148908760d486012432226c846802f043a00dc01e8d43267e358a10ec02f0352087410985f91cba46f4722421d80920872017c1a925121314017932e874b06a419f833903ee384c70a8ddb0bea3c6c6e2827704ce225c5e4805f081634da104c1a903ee082429085f51e36147210bc5db0352485c6f342099e560e6c0d4873d0a8e150429d81f70412379499385f51aaa3c6c88a803d1b821a7c39182170e55082644d908d0352082472d93271aca00f47238825237a3dca10ece451a8620949a08f6c841318041cd873d067e151c39d83330a8214ec0fb82090c42445493085f904ba397499f8d4326823912104c899208e0cfc19c87370e72087413b82091baa003c133869f17aa2f4c3b98e72843b0e6c19f873b0666150419c854503ee47d43128ad700f63c6c930820b212a0974816817b0a05082619f8333067209dc104869f04ba373c99f82671e6e350a104cf2b0352)))) (q (q (ReplayFast.packedGroup 6 0x1c0028611009218944094049805e001c00291ab048218440248ac71c4e37746e3861300be47ec7154049805e001c00480050c2217fc0d480f5264e01246ad8ddd1be6371c01883a500be46841338e2f0c3638aa024c627005e001430885ff235609042fd8057073206a439e85470a820ce429d833d03ee445430e82fb0092025c0918dd91bfa013c6e141238732048c31888a1234e0574990819f29ba363490e8d708247017c8d08deb23f639a207ac005235609043088e291bca373c30e805f23f6396a003c0f5005e01840028611000e1cf41cc873b0bf644e430c8009035200f42308e5b264e49146b240f58e7a00141cc873b0bf6058c003c0050c22001c1e1800908e246ac07a86131ca219bc20f815a81eb002400291ab08c2396c729863d0cde056a003c007024600240d48061212600bc0428031061e4c9c372402f801203fc07a8de5264e3552003c6270012001430881a90c3600bc03080071b9e370499380ff012e484a003c00500c2184430d83c3001206a40b0812b1bca37ac99391a11aaa376407a9135000d04ae0d480ff02563ca20b0c627000a17ec0d48033012e4c9c0078d81234222946fd412b8352424a04bc0050bf606a40188afd114a0122017c0050c22186c33c8393001217fc8e48295235609042fd81a90e5e350c68c8d331a62352499381f100ce34a48d080f91a6a0aec4528d471a561abc9b185d90fce226c44c8265228a225488586c50d8e16e42ab84ad09ca1174320880e801311c400286110c9e00bc0b08097001234e400291ab0c9e0cfc199825d035218440178161012e35042eb80a30bfe1cdc39c83c302f634c409584850c3618b41318d49113221e40d28d2d019a4e3a0bdc02f012e00142fd83990e7a1cec0b1d1390245025e327800523560cfc199825d000a472402b8399067a15140fb80690206028c04b90cf001a4eac08d4161800a46ac327833f06660974017861123923cac309812b0826415c43f80cd013e050c7b1412b9a72048e2308d4480fb436c8e4402f8c9e00ba024cd611aa635a4a948d56805f11c40028611005e00143088635000a46ac19f833304ba01f423886110a820ce420f86a502b61a24024410d88c2377205bc8a509a1012606693bc8083389c01ec4611ca500be79580098c3a1a92002c00508e200f403e80411e563c9400480411e5600f400281a9005e175c0248ddb1b8a017c0ca88a304c6132c70a4049800a00240d4803d00823cac0178f1f211a226c28e402f9c22378c6e680370bc210bc07f802f221900260208f2b007a00140d480491c26394401b85db0012373c6f2807b8c0e03fc6cf4009809200244648e5a801301240208f2b0011012602480411e560e6c01e800508e23d9c0d4873b03ee4c9c2fa84c524c23c6c30e807b086235846b28d551aa6176c998407b83ee01042fa8f1b1e5600f40d48e1102c6376c6e2805f112d013e13383a4809300f403e80411e5600142388421000a11c47b381a917d9010601e807d000a11c47b3804103523824024841b009e38a49938d5b08622fb2027c0411c1201240028471007a01f420d8f67035210bc5f64049807a01047048037000a11c47b381a903ee17bc0278e290bc210bc886882b1156012412091db016e38aa024c0411c1200140278e29085e00f401b81a90bc2443441390470bde0e4439e873b03ee117c52c801b0ba6185430c807b1c5e371c7169141057637ca01ec00508e23d9c020833f066600f47958d3900920eaca37804f0256097205bc73d0e76184c0c685d2809f01047958e090bde00142388f6703521cf439d873903ee4c9c3478d5b0d3638ac2188e33031a174c30a863719be38ba01ec041007a34e400280411c12389c0868e29085e01242388f6703520ccc29d81f71bba02dc6ad896f00d2013a05bc5db2abe02dc4648e2a821b010470485db000a06a49938d5b1e4e423444d80b71192485c71540b789f24bf201ec005007a02dc0868d431a6e4c9c0bd8d290c024bf2086c39b000a11c47b383330a7607dc024806f02c2058c0bd810d02c2058c0bd85db000a3c9c846889b00de06a431486070246373a0bdc39b000a1cf439d81f7264e17d42e985ff0c3a4bf46b2416387361cf439d81f71c2638542fa861d0ba5058600284711ece06a40fb81611c264c9c2fa84c51ab23c6c6ed82411b8a03e4133912c82c3180400281a90bb618a444d908d1e4e058c412816110ca492c26d41638a8e150429d8545074d05860d48601000a176c314889b211a3c9c0378049073611c47b381f7237a00040b093270bea3c6c6aa93371aa50586199853b021b013c6b140b7807a0e6c00284711ece1cf419f873b067207dc7288e11264e17d46b08f1b0ba6378c2188dcd0c3a394c13b8267179500f61cd800508e23d9c39e873b0a7615140fb803d016e04347088e53085e18742e985f91caa390c26684b11c8611c42a0853b0b4a165c67a410d821a38540fb80050bae01242388f67035205846e286070c5222743f58ddb00de0e6c199853b0996013c1318d5901f24c620b0c1f70e761cf41cd861d0ba617e47078e170bae01bc0d48ad705a221d489b91e51b26386430186af09c643ba086c10d00de048e0fb8f1b0bf22b5c312909502c215042a2913726350436002842f0c9e0e6c2388f6703521cf439d853b0a8a) (ReplayFast.packedGroup 6 0x3aac1fa8ec10d3a1a5c7618ec50e821d5476387111d9106364c0839b07321ddc0af40a1814206320d1c39b0732546a0b0c399073e52f20a9c9e713f2142c4f540fd8b1603f2078c39901e2054c1f583dd073622bc050816102be0e2c74d419f9d5606661fa8ec082a703c40508399073622bc0b080f107360e640af815307360e641fb819587163e0a0a9c39b0732057c1c58e9c81e30e641cd88af031a05840af8195073603c41c58f9281e30e641cd951902c200ac00d802907c206642b085630aca159c24a80d91de603c448c88f11212148c05a815311ee1a747f082c304b506661ce839f0b1215220cac39b1d7e0e6475788af031a05840cc8195003600a42458e9f01ee39dc00780d8833312540c6419582c206541e28910832b4a042c2890d20ce0e8c2b18908831b0e6c1cc818d1d5e3afc1ed8ecc831b0e6c1cc818d07ce0fcc7e7418d87360e647ea83e11fd905ee1cd83990c7a025420e416387360e7ca9d4161873a0e7c2cf85a10a910286050839b0732057475583e31d5905761f783dd1d7902861fb80a0825b07cc0fa879082570dec0ee412387360e64249841881fb0e6c1cf931481f3108c90640f58f7614ca05bc7390b0e419a050c39b07320ff41f58fcc81170e6c1cc8241085a022c2f180a123b63f7c7fb83e12109028601a824111621e54884409787c23e4a045c39b07323d847a28f4b0c7e00dc2f083e125ea1962040c26304ce54f47b4405780da203201ed0472216417c86b402f80c200d4898400f8ace4d72004c4310819001e02190de800b07dc39d873d035200141cc91ab0bf647243088295000e002471a802f1bea00f4254887f246e377c7468e37001e0e6439e85470a8214ec6e480570a0e445469d8f711c7d015e6e48e1f0f3e478444b8e3f0c3638ea01ec009000e00bc6fa8e35000a18442ff91c9052a06a42a08339067a151401e8e371e56185430c8e1f1c7e13fc17d879f033204b43fb8d97035635ec99d8d3a807b0024003802f1bea38d40028611035200f49258d7b0346015c71d861d0c3e186c70f879f025a38fa02bc009007a189c00291c9235619e436b90fb246d00f60048007000a18442ff81a91c7a27d400380090352001430891c9052a38d471e85d9007a38ec44d91450d8e1abc71f86210c46387c6e493071bbd00be00380091c6a00148e482950c2217ec8d581a90a76151415d88a51c7a13446bd9237096a00bc71b85d921f600f630e861f0c36387c3cf803d1c7d00be00291c9057617ec452853b0a8a134443f86390c2100260048005239200bc36b805680fb472436b887e805f001401785fb114a14ec2a284d100f900be002802f00fb21fc02bc487246d013e3118728805f001430891c9052a06a425480090822103c201802f1a6a37e46fb8dff1be61764030803d1c02186c3118dfd1b86225c6ec40498c8e3642017c0050c2200bc311861b0012103c20881a900921f346a04049800a00242088611005e188c30d840323920ccc19e82c9028606a402486311132411c0278dc71c564bc46ee404f867e0ce413b80050352013c07e8dc0809f001430885ff0352226403088a1234e411c0278dd123c620e2027c739237e372c0d58ac4809334e46998d451a62019c44b402f800a0024207807c8013001419985fb23560cfc9948806800f01240178627001200148e4804f00ae1b5c39685450a76480c30886230c3618840038471235606a43188899208e022c3d090fb0f16501c23a8be706162b3202bc0050c221bfc027c049001200bc313807d000901260048007000a17ec29d8545014202da004c02f0c4e00148d585fb07321cf439d887f246e0024007d13927810026002923710fe00bc31391ab2782001491b80092356003c3378e44801f00142fd86110c3648dc0178627001246ac024800f00ae492c4528728809300142fd80070a0e184430d9237005e189c00485ff235606a419f83330092028439590010f16292423e8c00801f00142fd80070a0e48dc00491ab035212d402780a10cde38a46fd8dcf23c2003a02bc66f1b010126024804f8cde3972024c5d90c5219bc44c8e291b9e003c885806723a100f635791d1228e1b1a017c007001200142fd91ab0a76151402484131ca200bc05088a509a219bc91b402f800e001402484131c8600bc71386110bf60e640d4873d0e7637e402b8dcd227200f2024c007000a47248d5815b10fe013c19f83330102050c024408186660cf436b82c880af47842308e570c36394a027c00510fe056c00385fb0a8a028445288b88093400404f402f800a0e842038e86800f002400285fb000e01244528057005e2b1c00286110bfe06a47148e271af24c9c30986190066356c6ee8e2b009e371a017c057000a17ec02488a523920aec00386110bfe46ac12081a9012e38b46bc85d9006600bc6ee807b0c56371c44e88a10fd6469c140808104c636541759292812f07dc00285fb1e36015c04b87931b81025e00286112392015c0fb85fb1e3600bc2a083990a761cf42a3911500920aec00380090bfe06a402f8161010a469c4508ea880af001400380092356090430881a91a8634e49938f2b0c3a34a46998d411a8a03e426a912c8093001c00286110bf60e6439e85470a820ce429d833d03ee012469c8d351e36445430e8d3105f6352416a8bc68093)) (q (ReplayFast.packedGroup 6 0x163c1bc81832aad0f3e1e28466875f1ddca0243ad83d6079449142178cd649da014c029042d0eae2a8854f13bd0ea636e83a786ee05b490f439f8dae4dd21c7c3a31f1d0a2e09e828a842f163c10b43878cda4b02187c66b25810c061cd839908460e8c2aa84bd1c0a16b20fac39b073e07d216ac57306c649dc93d82d485db0d8433684aa85d30d8480e42d58cda4d6a161c37f257d0aee1ce83990ae2123c15cc0cb08a50a2e1cc839f29850a061bf92d084a715c4951423d8da20d741644217a69e08561bf939084270d44836925483eb1634a7341f3812a06fa0d1c57b032b11d443741638c7a1aaa0b0c6dd02a715f420240f1a162167205bc567016d02863c585ab0922000c24a8905000607842c481a91291022e2c2850080370cdc12b400382a6000c00d83e302c203c40b1839907361c847d583851f09006e04583d90046006c050839902c20e6c0a9800302c63e0c39083851f51058604583d90046006c04d815300060f741fa83ef073605840ca83850d423e520cac3851f21058600183ef07ea0f740a9839b02c23fbc3908fb282c3041c045415380060e6c1cc8161032a054c0d1419f8712067a0cac1f303ea06520a9c3d90116008c406801b232e026c001839b07321c7c38c849509a614140a941f587ea0f741cd81f307163e520cac39b073207d41f4819483eb0e2c7c441f3873207d20d1c1a303e60e141e741f583ea0f741f48fe683eb0e6c1cc8fd307ea3ffa0f9c39b0732556a0d4c5670b4d068e001839b0712068c1c58f7883470e641ee819f87163dda0b0c00302c20fd41cd83dd07de3fbc1cc83af033e0e247d9416187360e641d7800302c605840cfc01b0046022c1ec800307360e648cb880d0e3e1c6428284d30b56054a0b0c161070e3e0c1f18f8482c70e6c1cc81631fa20fec7e6416387d20f8c7eb416187360e647d583e31f51020e1bd92d0810314d40e9400381160f642e1839b0046006c04e8081042a067c18b8003070a3ed2001c3d90036008c045809b01de02740c28081033e05842e182150b960c5c0b183db000a000c07891cf1edd000e1ec801b0046022c04d80ef013a0614040819f02c2170c10a831702c60f6c109824100ce47ec0018fbb0d2e3f02001c19f0036008c1ec808b013603bc2e1816100ce0204109824123f608549f58981013a061418b816307b60a5404182d50352068c00141a9a0221a5c81041638b86006c10a82130b964fac1208295000a008c1cc8fad239e3da403391fb1302020c7ef82d50d1e1a547f187111fc10586045801b00460f6404d839902c2006c01183990736022c1ec809b1f9e058c7f9419f8036008c04583d901360e6c1cc8f93020e067a040c39b01023e4c1ec839b010206a47f98f4b0036008c045809b03e6090c0818ef883e70e6c7a583991f9e17a402180ef0b96008c4ac91090f821fac1408263044e3dac1338ff70d1e040c12d41a9873602041cc8fcf0036008c04583d90136058e1f881071fd902061cc808102c63e741ef8f8682c702041cc81a9033e0f6400d80230116026c1cc93250d3a123c12d8eeb1f0e058c7cf41a987b20204011808b03524c9434e94e283530e640cfcf9907b63e1a040c01b0046022c1ec809b07360e64040819f0d3a1a6c1d781a912b207cc12181031dfe0f6c77941f387360e6446341a98cda26040d1d07303e5067e00d802301160f6404d839902c3041c0b040818046022c1ec839901020584992825b12b20e6c1cc819f07be11141238fdc833f3d7c122901a810302041cd83990d2e1a541c583ae82c710cc4c8416182c23f541ef900882c30f941ed8fda8103006c011808b07b2026c04081070d490206474801b00460f64045809b01de0e3c1cc80f10d4e1e2c38d87210e2a25f40b081631e8a3f740408fd50bc60914140847f23b622a43f441638c120f6c005900b201e3eec80880430bd218fc91586af0b75058680683db1fbd03c600d802301160f64050c1070135022e1cd8399115e03c40508163031a058434b869d0d42057c0cf81f5034600d44be808b07c23f747ef85e3048a182431f808122121ef445987750d01022e2e5839b0046006c0148ff503520914377822712b23d74837825b01160d7c08280d883eb02841cc839b02c606342e186a102be1a74078801b042a43944c081f38eee25f20d4c39b07323f3c7b58ff51fee017c122849f237d068e0b0816307360e648178f4a833f05840b1839b0732025e04b8f8682c305841cd83990142058c0c686a102be03c44c0897d0ee2143c4c280fd12f10586078816112ea14544be418daa320fac20083f71fa1058e05081630d42067c0d14163831a1cfc05085c300360e640b18eaf03461a7434b90e51daa3a7c76b82150bc218fc7498043048a195c4588795089d058e1cd839902be067c0b1871f1d4a06a41ee83871d3506a61c38e9c833f0e6c1cc819f034b0f741f48eb082c703c40c6816102a602841cd8399073e1a7487284a70a6a13fc0b187191d4a531428a897482c31b3c0b0418d814203c41cd818d034a282407e89f92ab227e41cd839901c21a5c1e2819e834b03c40c68a0507360e640af80a1035206941ee83e91d621a7434b8eb31d6a1d043aa8eb70e223ae20d4c0f1031a28141cd839902be02840d1869d0d2e3b6476b87110eaa3b6a0d2c39b0732) (q (ReplayFast.packedGroup 6 0x40c04c80d70366074a0a5c0051b5a08a41218d59029634dc022810320a1052e0028dad01fe1e940a54229800a36b42ee82291a6e0ffc07f803500f61e940a58dc484530cfc19980050452095c2a08339008a1a4470a84611c1201bc036c1030581015e0018045067a15140fc805700da41448cb811b24810b063ef8098845308a469b8bbd106a040434891b91c2a00146d6833f0672371413b826714a602f40818d58845300146d683ff006a21cc34890bb1c2a226c815411f82f6047c708887d000a36b47098245067e0ccc12c8bbc823f14ec2a3845102f6019400282290bc20b042fe82dd05de047c005844f00864bb208fc2ef000a0fc41238dbb023e36ca177c003000a0cfc19982590e7a1cec6da8e37048a10bc61c898d07b61a9474a85d285bb000c29d854708a2001419f833304b21cf439d85ff0ba60b746da8e37048a10bc4c642dd83f2181c43e8dc9085e26fa160c71d00c9091e2f08043048a4752114ce391ca20fc438e80031ca2001439e873b0bfa397411485ff0c0e174c0fc8dce845300146db8043043a39120bdc72100c9052e8dc8e08822b091c6a84067800a36e41228e5a80cb0b0472c81151c66052c2a0854500ca1c6403384ff1c9e05ec1f583dd1a963874025919682f736947398339067a05ec6eb830305ba2fa2032c2c11cb20454719814b00ca019e38c8e7309be393a032c2c11cb20454719814b17e20bbc735860900ca20ec25b82291bae019c8df8dee845315042a282290a0101962dc83c71bae01941148da485df000c1608e590e7a1cec30989670c76174a160c1151c6615042a28e4f07d20b0408a8e331c9e052c1f48605000a36fc2ee87130c5e39c444d88992176442c01f86471b1236940d7811105de01c416b81831bae136443693051a950b0673984ff0577137c5f8428b813e039c9c34115822a393a113c5f71e3507d60849414822b089c739854106720cf42a281f51c3a04546d2850309c622fc6eb830305ba32e41fa83f71cb20b046a5411583ea089c7398115245e396208ac0051b7e38742f4804302961cec39b860307ea087417891011ce2362444d82bd022206bc8469117000e013425494bb022907d616786170c3a39640fa840107f6352c72092ff0d4507d611382cf0c4a185c0fa80051b7e39642ee8dd71ce64c0415d889b1a9642ec14541f59ce639646eb8da509c60b743e581f50e450aee0028dbf1ce639642ee9301006a22848d3805f24510a2e03c814b000a36fc02581b1013237bc92181031ad5089e2a0833929ed07d67a88d8882f7000c0fc873d0e760fa41ee8e591c3a18642f685d28297380c1c28dee8247226c86241159c3a39940028dbf067e151c199853b1ad6097c22c824929dd03f608a906b065a074a063c49d099902f612192f2816f000c05e80c68143000c06188dc80573c2c73e81871d1100a605c814a80471a7435084aa800702844be80fd0516000c01582bb07360e64014857b03ea008c2cc839d0eea05ec9538a0113e6278c4e8811d09360e8c1e28e070601008e001802903ea00ac2bd80fd05160aec4ea80231402276423a80b70b3a221446d8f6501ce268a05bc0b70005008e00181f5005603f41458023016f05ec4e3402381fa0a2c01582bb13aa00a42bd80b70b3a221c442802313e6278c113812313a1089e24d839b07320e8c1e28e050805008e2088003005615ec07e828b057627541cd83990e6610144af86dd004626e44db817b0936108c4da87c707460f1470240238006172c011831502da039c11382fe816f000c0bd80b6882300ac47288430246000c0fa802b0af603f414582bb13aa02dc4e3859c805707b401588fd082a246407e840d86c615cc1c392c10cd64e72015c1ed000603f401581f512220a2c984847f121a153448f841120b2103429a859d209a2214a0d88fe882b07b407e828b121a000c01581f51222126c984847f0a9a247c208925524c6233408e88db080a257c36e88ff06ee0c54826816d0a6a0bf419781d2881b03f4001915d082903f607e80a112fa079420640fd8246028407e897c897349ac953446390b22102145c28b000510662c08733093615342ce888511b621843ac875709d20c8423140038832000c47644b586c219b487a441391b63d9205bc471016e104a257c64f2581000e00180a112fa048c0f5892e895b193c96e449f8192095a22fc49308bd12163b8927288ff15f42bc8a0088bf18f4354445d86e6116e33f8f3088a700146d98dad096236ea227c005001609146ef43ad867e0eb2222d07524e510ce2ab849b024a498a20dc3c508e63f3220cc0a112f9105ea019490882711d4209441588fa11d4484441388f22702208c775123d103e2ed8043225510360f688f0873b1dd43bb8a0c85731544a5340b7873a0e6415c402b816e00aa1d6c00504b10eae002833f0666096215cc571057100ae4be8029805200ac1d583ac88070e6c1cc84230746381c40443ab82f600ac07ec00303ca2522015c77f0ba20e6c15d802b02f60a2c07e89c70b1e509407093472aae19e436e81570756100c3bb8ffa87570eac206877713fa0f144e7440d938e10342bd8479078a16744ec88850846467a206c57b1382272423a852d110a1672201c9df13fa27bc23a842325a90f66417888a805700ac1eac77f058500ae3bf802b0046) (ReplayFast.packedGroup 6 0x1b42a083390c962b5c04380fb147a29140739292810f2b5c69c8efd15ae1c5c2a085452526039c27f873917ca2fdc5f88a450dce03ec6a4406d8a820ce404381dc80830024032806d1b8201040058d32810f0bac0d8828a8017041c005809e80831c5c0208deb1bc21004980889922160bd48dc8ddc80db01b40f780410e72181c0438d330e3a1c5c6f48deb1bc21abc200896917ee18bc44d8899112a411c34c8f370cfa379a043c54106721f7c020806d0c0e021c317889b2176022434f8de48113080c6aa806903e9021e3038de107d20fd46ee8ddb00de012c97f8de51182226c85d82031aaa11240fa81b3006101b60028da88013019404e800900831c740334009817a019400480410112027406b8dc100be0c14002872f00da431444d8899114242ec82391a71e6e0dbc38b8dbd1a4e00d41028873010e0a14a4b87fb05c2065c726406d813a002402080891b82048c07f806d013a00240208dc10c0e07c485d80f3112903fe044896880db0194004804102f601b4044809d017a035c6e082d905b6181c182872f0e6e1ce435786e10c5e33c444c871d208e34947338f3704d20d2c888838c81e70194004804102f601b4044809d017a370439c8bf70c0e0014397862f1132411c79b867d046636e46918035040a21cc1a6812881af02f404e808900ca05ec004804100da001406b8db91ba2177402f822081af02f404e808900ca001407f805f01e6035c38b8dbc81ff01040048dc081e71804002805f21ae411c44c936301ae1c746dd40d78bba088205ec0bd001234ca05ec09d00ca05ec004804100da0ce42a081dd00d202f40818dc11bbe379c6aa931f08c2376c6ee804b000601a40718f49215205e48e040bd836202646e08ddf1bce012c0228ddb263e355204ec00902f6378a044c17b0012378c00480891bbd01b66f18ddf00da02261fd8de080db378c0028da90bba370430386790e3a1c5c3178de91bd6226c44c90bb208e00fc8d88d731b1e04440d7806d00d60b5c0088ddc80db2264823889b2176378c0028da90bba370468f872f0e6e34cc01a8f3717ea21cc102822f06aa04a2033c0050bba17646dd4061a18a18bc3018dd480af3b8c1ff84011c69010602085410672192c0d040418012377c6f38209021900f692180338c0e45ea005c3390a821f7a004c00b00d20024005804b0a820ce43ef809c806314ec2a28632805f150419c806c8017002401b817b00ca00140188033008200bc0058db51a5e0ffc5de402f807a38dc7288d411c4e03fc2f183e7005d010601980370d2200f40208e36807b3ccc5de4033800a00cc2d98691007a002c6d784611b7100f61218d611aba34a46ad80ff0f4900ce0028057010a03fc0198db71ca21e9471440338006021407f805d00a200141228db51b5e0ffc2eb91b30c0a018415788991142118401991a700ce35bc04480a304e6369c4b3803d056a362a042c0051a5e09146a1403180ca05ec018800880af113c71c40318062015a02ec00500ba04546db405d848a090c6b1405780221a92018c037000a1cf439d87370be616cc33b86912a22015c018800b1a76357471d8dc901e6099c05e4031867e0ce413b8031000a34c46d38dd120c2354a018c0050c0e01740428d2f1b7235441ff826700620e92042c5dd04860b04694405d977a2ee41ff82671a89015e0028db51c6e35046b08e531b9a03fc1219124806f001419f833304ae16cc1d6400982f600140048db51c6e38442f480370482015c6a083f301fe4c8c017805f1c4e46e46e64057867e0ccc0028257048236d42f4804300ae373488487bd0f8642f46d88e2700ba06cc7218d7f07de1cd202ec04500de040c04c403782f600247088e371e5a05ec0048e11072200146da85e90086047c032873d0a761cdc2a28e430d22394c01b8677085a48b441388310f2a081438e8e55099a12c40018295000a36d40f7873d0e761cdc39c89c30db6338c67285d31caa1af42ff8084806f05ec721853b0a8a17c49758e5509622fba004c11f00ca001439e87370012002c70580430d2238ec300803710fa103c21686770be238f410e8e34806f00140058e0b0086090443990bb113621f490c4009823e019406b80370d220fc4004814b1c8e150429d85a50202165c0818a90801300241f8853b0a8a1c7422984cd17dd002630083f10e7a1cdc004840f229210b444d90bb266a090433b85f1229e0172042c67b1125017602185470a8214ec2a28d67043a4d2a01bc065023e035c1f885db00ba1a44042803700f6052c300846125fa356c8dc8d52829700146dc80091ac902160428d4480bb019408f80d707e2017404286911a8902160028d2f00861cf439b86012432103c44d842d21764cd412086770be2351c10e8d3e80bb019408f80d7029607e41f885db000a151c2a0853b0a8a01743488db92432118444d8f41211a3c6c8ef85f108a50176032814b000603fc3d2803703f20fc42ed86910452486444d88a1211a42ec8d38007040a0224042812500ba46e46ca8d790146013415a4229a37238aa0a5c3f1000a0cfc19c87390296369c69880ff17ee1e943488dc7081637420a5c3f10bb6001419f83390d2209dc5e482671b723514021807a81af00146d685dd045209041218d590296371406b8d3705830ffc01a807a81af0ccc29d804500d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x475c02f8d78806f475c15b85dd0e761cdc0879177052a226c84680070952017c6c2870f0db617c401b405f8a820ce40ee805b822206b4023911680af00146d48005070a36aa020d1b9001500de6c08d731b0e180c1234031801600bc0208065001200bc00580310d7600142ec80371b6602148dc8e250c0a45ec71283e50c4e22ec0028db30402021c6f0403780621aec00285d908020fa41fd91b91b5e022469c8e1f25fe38a434c8e2b0c02230444d90bb040200d61228ddc806307e40188df7115a37fc1fa8f1b0bee37c2018c035006207e401b83e907f60fd402d805700be019c78d84f31015019e2fb85f11c25017e71e88051c2d016e1fa83e903f2016c78d805f0bee0044733405f8022385202dc0030e7a1cec4058e2d1c5617dc89c4057806e0fa400286012372202c7168daf1ea235e446090c1220500de7248037008346e44054037800600146d985dd03f21cf439d85f71ea2174c6be85ff232900d60fc840107da0fe47248e25044e383a018c1f91a7e351c1f483f51a72089c69b400b805e00240328005067e0ccc19e8031006e015c01a80410016019c6978d3f1a8e0fd469b85f71ea21a7c02d82c51a56350c694825f00bd019e002833f0a8e0ccc2a0853b067a151420083f91b66392470785f71ea21a7c02d82c51afa391412f934b00bf0a841248bba808337dc2008d34806b34c42008dca8017001419e83330d760b1c19c80351a5e34fc15183e9001634e413082f91a5a0b4c5eb4035800a0cf419986bb058e10041f68db31c4a00d4042922b00821ef413090470ebe366201bc02f0c4e00240028031066614ec39b8739067a15144b2896917ea2fdc03582c700ce1ca45ec86dd00ba01b41a8809d1e1e1af436084cd006e2ef403d82a300be34bc6d98da70b0215f40d590c5215e147a03dc0051b5634d46e18035048a01ec6fd8df5088e16ba02fc0050e5e0a8c14d8d1d1a5e369c303805f218a225c110889b0eae0dc444a88e70462205a04ec067000a37fc6a38dbb1c92374c01a90c51ea64be2035c009005e00c419e833900ca1c3c17d8be50d761ce45fb873717ea15140358acb060e06fc5ec813b167e0f4446688db12be464c5f8406b800a37dc6d58d351b86177401a81a70c0e017c232403180120014017809d0f4e06ec0358031070a36a46e0919d1ae500c66fb8dd907f60fd410f8df5009646b42478030813b0ce42a085e500ca0ccc29d81d3167e1e2c0f28bf2811302141f48060810b37dc1518e4880c338b41518df280830cf419c82fb1bee372c0c48e4c8017352469a8339067a002c698402f805e0104032800900c21c6c002833f066614ec2a2809d0bda17ac2668259010a37846f4806d1a66376c25883f7192502162a2853b099a001439b8085011202f46d98dbb1b5a0fdc78740898a8a14ec26687371bfe022478740bd817a09147228e131cba0fdc15b40bd977a2eec1518e1707ee3922042c0051a6a34bc042930f1a8d027638a8061000a0cfc1998339067a1a5404e81f9289a0bec34d825929ea0c7c6ec409d80061cec39e8ed0811337dc6f883f71a6901860028333067a0182020c02f001201940028333067a0104030c71b058d01060328009005e1e9c035871b066614ec2a280410bda012c82b91f109a206b404c86752305010600183330e760224002873d067e151c29d869b0d4218ec31a825908a201840dd85d30082074c01380de81130a5438d805d008e0ccc29d85450f4e01ac0d68111230602640a8867520ae1332036c0051bb236a41518de880bb001402e8dab1b760a946b74061983e262465e8e7880bb447415182a71ae90106002805d1b5235541248de4807b00146de82a11b0d00be00487be80170bec0c4400980ca05ec004802f007a002c6a0403d9bc600f438b8e572372389c72180051b6a00d407d9122807b373438e87171caa395c72186af0c1e1a640028db50bce373402f81ef067e0ce413b8e5304ce46fc5e4895d0f920fdc85d88951c2248e431f8d610b663942017c06d008200bc032871d0e2e019c01e8401147a39346e580110c06391c8d78210807b0194036804100121a6419f833904ee2f241998279177a1a7c1d6402f80da01040048065005e0044002871d0e2e019c030933f011235a46ea803d1b7902260088067067e0ce413b80050c0618ac44d809d217602246d3409d8c060cfc199800504ae01bc03380111136226485d904723621a7c02e809d017a490c8848d65000246fa05ec1f1000a36e46dd82670c7e1abc4c38894813b00146ce8db70362490c0fa8d6280c3019c19f833904ee34c46a48d451a8e07c430384d50d5e18ac4ae889b112a1a7c31f8d42805f0104036800900ca018404e871d00ce3d1c40584f9000a012c0178daf0c56226c85d92431ab604242249160805f202c02584f9000a151c2a0853b0a8a0fa46d9862b113642ec921934b00d200ba043c0051b660914043409d806e202a043c4d710150186020806d00120194002854106721c7438b806700c2226c44c90bb208e021c6a48dd51b7a38bc13a924304c635a408393bc810f15142a084ff010e15142a084ff000a018444d88992176411c04e8daf1b8e490c8d88d5b1b2a042402280690362026204ed10b10ee0aec6e58d99020e06c48414089a486354a043cd39057634fa036c04100ca) (ReplayFast.packedGroup 6 0x549a0c1c0170026060a1d7c25b075b472422a43a5823a071a124c6d7286608c20cbc77904921b3c0cb41898a1206220d2c3eb0349091e184947883fb1dec12341f583fa07d2104c58d0411031e2b080c681130cdc04441af8f0206ba091c44302450e76331938286df0dbc82a429f869a0a7a14bc353052d0e6ea1093a882ab1cdc0aa409da2ba02721ccc5811cbd047e1ad811e86ab0d5c94b433f8afe11ea181c35526dd0c061b9929a85f74de48a942f7862a51f2044c33f0111021e3bf808685eb162c102864c85e31b3c96142ef8ef649ea175c04123950b9e9de92bc85cb03349f442dd927a07944bd42db86be127a145c99905b64aac14542db868e0d2449f42d9860e0a14a5842d78ee2257a169c37728690b063c193468577161c95b42b5878a3f4a157c589091a158c2d242a58f16168a151c77f268d0a861429484853715441d7428b868a0d1c4c442878afa1d6a139c73906fe41c20d3d49711be3d920c9c7b911790646247810a82bf057c0c8818f03363c320c8c15f1d02061c745402b82be3c2c01581911d15057e0ce81a7032639ea04dc2790041006600c802703c224f2013c78b001d0066133801920e6245200cd07300310086100910e803300643b98027123500662c485c5003200843c591810b56220c480809b23e209cc0af42778ac249d213ac781058509ce2e68021092242a212ac6e704a9009e0108027269e03b2134c7872075099e3c3856526b9095e27f85010dba055c9044255850a5232124c6f70de2016c3db42478cb6091c2d885350a7e423c19884fa848f0cb419b908f0a7213ea042c085098d05760c6953902ba09160d28eaa8483513404c40d9803a004c06c4231873e056c9f842298e62155c3e342158b1e0852113c37b0005089613c910e83f31e040fc42218f0e169a10fc03b24e5087601d92548423508403d4209894a05e428142058e0e1c0c01b4203862e06e2100c4131035000e2c4800303b907e62b3928c83eb185435b803683e313d429a864d20e201da0f7c0a3009a000a0ddc361261a14a48478661006d06be37d9354835b01d485541ab8c86187401b41a18d66130c36d41979cc21edc197832d21da1d9c343805a8313126c2bc84ea82f7059c0b880b6829721dc273870a825301449c683c10bee0f4a091c645014e10aa001c0030569047e001951c822b000ca7f410f80064e52086c00327bd042600194ce8203000c9bb40ff8006536a07dc003275503ce00193b481bf000ca24400d8006003206bc003293902f600194aa813b000c429409980061eb2044c00321d1021e0018254810b000c382407b80064d6203bc003087d01b6001935680d7000c930406780061a12032c00326e1018600192de80bf000c84c405d80064b9a02dc00325b5015e001865c809f000c84d404980064902021c00322650106001921c807b000c8a140378006174a016c003005900d685485c7085500c62c586f90dd500be24d80298aae498a005c57d0329002602583ba800f43c417e82248003002c8dc8003006a001c018800b03f200bc00480050e7a151c39d85410a7615140008f410c0a00dc01486230ba61ac42ea805d22ee015444c910b0c8e362c74881110f5900a62a28547000a150429d8f41005213fc5f84037801600d400085450a8e00142a0853b1e8200a4004802f000e00c43138333067a00dc36e84ff192a54dc39440378006002c01a80010a8a151c00285410a763d04014802f0c0a0e4c0048007006207e410c873d0e760ccc39b8739067a36f431185d30d6217542f982c722ee36dc4d58c991936325444c85830a021c040ab8e91191a4d9c1b88c1f05ce194c14388928053001426c84df09c236f417b8d8a800300240038031000a0ccc19e80011ea20b145ec80030012002c018873b0e7a07e400380010bee174c7a885450a82188c27f803500520aec01b403b8826233201bcdf3054235e2014c03d1c010006001802f0012002c00381f90c4e1cf439d80010be6013c2e94001801200bc2ee800b006a00c431380291bf638a472e860522ee0a8c44d88992176442c39482050c8e00046ce83c709b20bda014c003000a0cf41998009058e00bc2ee800b006a001c01881f9006e018402e860522ee015444d8899114242ec88591a70406191c0148d571b2201dc8af4029800607e415192fb1ace36846a38077022206b40168029013100de002833d06660024163803117b100d60038031005e002400285470a8214ec2a28db31bee17740208e2522ee226c85d91031afa3d4472480852456080401d934b0b6600da003c031001600bc00480351c1e46e40028db30bba1cec39b8e25021e45dc14a80851136423485d8007266a12a436d85f1006f39141228de0806b000c018800b03f200bc00480650082015c2ee80351be2382430291771136226445090bb2216469c881864725f635dc6c98d37008e01dc088802d1bb6490c0518d58806b00d46f986050bba0b948bb82f11a6a226c44c8d7500b6442c02440358bba0adc01b805f05ca38b403380430bba1cec39b908d2176001c99a820509520a5436d85f1006a38a202fc5dd0e76150439b85451a72351c0879177052a226c84690bb000e48b499a84a90db617c43878d4309fe352432a84df19d100de15b85dd006e38b402f806791364c043878e2e80bf)) (q (ReplayFast.packedGroup 6 0xe4c1cb818929b2218c2bc83950b9a24e43988e4b0f8d06260c48939089a131c2e6893a898f0b0449b85790e661e141b1857307220e5c1ca9277258e398435d8933097621540ea8809271a386a226c18912720b0449b876f29821dd449d4407858224dc23a82ef1261062616089370eee062449d91cd02ae0b0449b8579072e0e4c1ca84eb10ce1e643b6867908dd0626160893707220e5c1c986e7125a101c49984f912560d6c18990d502ae06244318857097a12ec08e86bb2479101e16089370af20656160893703da23aca6a8927031e065449842fb8af20e5c1c994d9089a1e5c19092ac830f1ddc3ba8a0a825307ac09482c112a227a40c382cd8ba6281a121c04f23d9061e160818705e2280a0c3c2c1030e079c489818f81ca16ba0c3c2c113b617542ad82c126f226c41a8858107220e5c1c9839529aa265c32a836d0ee60c3493988cd11a6235446c88610b861fc4417882309d60c9421d838d030e090c15441298582175c263895109aa1754160850713b604a450185570bba14d429d818f13621dcc27c418f895248dc1c8839706b6540417d9151031e215425e811d059a073c19a833b0172508407f418f8b020e5c1c988610b8613ac0c784068bbb155c1608391072e0e543d189970caa4b244d8835b26d6075408e80ad097a118c21d4507858204a450181e7122619d41ad8773086626c2094c3630ae612a4160907b0bba04a226ac2c1098e25442eb850709aa15542ab89db14060d8c2eec6750bab079c489450787223832263c5d70722175470685d70baa12a426c83930bba388428384c71a7917762eb85d50726101c263c54d07220e5c1c9818f0336131c0c444c5898a237a203ce21080e34f22eac54d09ab16043998391072e1352283c06f2a56141a26ac5c309aa21542ea45d78582175c2e885db83d6281a2ebc2c103d61dfc50345d5830e12f22e9c77f0ba3038433c93470dba0e5c1c983950afe16a427445cf8f3211ba2e6d1cd20f607bc95345b987220e5c1ca85b88b9708bc42845c582ae4b522e1c397072a1ccc2c08808889b0e5c1c9844c8b77158429645b98aaa10dc23184bc8b6f215425e447f88fe203a2d9c391072a156c906927289ab0e5c1c984d48b5f038c02782528b534b4c23745a580be00b41db84ce858341cc160459f8d4e1b24033458b892a1e3216dc67509f20d6c4d742c18f160b6c16089070a5a159c0f0894a8a5b1e2c9ae452580021522272d199215616f400983bc85830b0413a84e48a470ef406344f380f242a2160c52309ca161c3c192b123020b0400786dd1f8a47e4292839707260e54279852d121623bc2aa850b0afe07042748e23244114b61c981e1129a2504285827d1f2513ce27989028a4b243c0f0894e8a4709dc27245218c420b3a272c58909ca147e2b092a089af1ccc1cb839509ad089e1af909f017e074c067822689cb162427282218aca0882272c4e5085a46043c59073001e147c2908773123a07844aa4521922e07844a9451f87220e4c7f28ffb07760ee400991ba89f30e441cb92550d82446a272c4e509f2142c28c90730b1246043c5800f0b4e14dc29081e1121e147c47545219242253c28fc16f0a3b464c28086fd059d13e6839918112061e2c8c0800f09e707844a344e589ca41cc48544e583c2009c4a6444d889a4922271d26506fe47349c5840489c341ec06d841689bb02540b791930e2e06f226dc2891ea9135e7b285831dc11356226886309d5133646a882f0875132e35d87470c9e49a2263c863098b215c25e44b78b12159c2d444b189d2218442a449f8c9e0f1a246c9d72552253a23fc79908cd11ee1c9839508ee11a2232c095036d11864aa89e126a22472229ce63102111462c690cc889f08d4a30444d872a0e5c3e344498c7a121c2104447825e0282221c589087f037c0ee40fd81fa1522209c64f0ede49da1edc28524d9040e0819416803300641ed41978032065a17ac01905e90bae00c82ea83df00640f74085803202120bdc01902f506ae00c81aa840b006410241bb803206ea113c019044d000e00c80028423006410840a18032028205bc019016d047e00c811e8213006408440fb803203ea079c01901e5037e00c80de801b006400640d78032035a05ec0190179027600c809c8133006404c40878032021a0aac01902a901ee00c807a80ef006403b406d803201b2035c01900d5019e00c806680cb006403240618032018202fc01900bd017600c805c80b7006402d40578032015a027c019009d012600c8048808300640204037803200da016c01900590cfe211833e8823073c0e8832d063f14d40ee42dd892216aa16dc5890b450a2e37c876c84e70dcc81e41fb8912042a0fbc58926721a848bf4019803225ec0fd81f705ba07b40f588f3124a039c16d828b12b6255c13c822f082609cc2c7836306b641344bf8961063e258c3bb94b9221e25cc40e9351119e1042209c36b1306104c7b2867f207d10be1ad8674882b0c5ca00441392f61dd44c14411a4e625b2207c551202a4952205c2850f2110162c482bb2721100e3ba8aa887e71e2c46143f181b65242040c08103b9076603880ed03b254921f7c6f505220bf21edc56b0d9e1e143db86650cb613d4391832f0c6a1d9401b43d38b161274226936080c71c9c031872c87a3122c8b643c786c6) (ReplayFast.packedGroup 6 0xc6c0a485e1257a27a20a4c2c1015a03240a485ec86370b0409d813d063512be1608391072e0e54953907b24e24aa408e80ad13d2276c0c484bd10b620bc25744f9858216b4501877303ce13e448980e7134a026c4cb835f29aa03244f481cf080e26c409a941f08a5026e1a58773013516b616083910e6e15cc953907b25c6079c48992a9214216340738997134a114c13c867f026e03f496b87531f1513e6160830b25b226ea275c2c1061a0c1c2f7893689730e5c1ca85570b5a0b6e1c883970aae12f20a4c655132d00c60ca81150062052416d82ef87aa27ea16dc2c105de0b6c1ea89f688ff0b049a8915d063727a420389b085b71cc41cb8393072a15443bb82db0efe47349a380e121d619e42bd84751c6211fa16dc7770aa20f544eb890f031e0b6c4f242ef858207b40f389f7050224da0a4c115032a00c450589ff05de27840a4831b123905261608a070aa21ddc0a489f109f226cc25c820382de04ec1014149a5b226f407389a906960b045038777029253544d9899b060e1356939827920b50bbe08a82c1140e06540188a0b085a0bbc18d8461097307ac49d431b858207b450342ef93e20bbc36089b322ba0c6c49d447b894a05e409a905286370b042ed42ef93e20b04503855107220e5c25d885911a60a6a018c785063649dc018866b13c100c618d8031042e275a018c3631cc24b1c93b803105de4b5a0d5c54f07220e540d594b3086d06ae1c883971082216425c40318d9217c41c88393006206ac7e7431b885a0b041c88397072a4b0417892c300ba1e1432781890d760c6c25d885b105e10d423a89f704da281a18dc9e513e209b63438030832b04541608951129e06543b78775058625520cac2c112a209b40ca82fb858225442be8393072a039c4a082cd8cfe3d94427846e832b255408a894f058225440f582811241061e2bd8468822b04540ca8187022a255416089510eea1f8447181ed11de3d940738940822b0b040c389510af204541cb8393072a0dfc2c782cd11de4734a10815702ca13ac229886701221e64234847108ea252c05b810a859b0b040c381ed12a1075e36e8779268d06560c381950582254408a89550e661dd41b682fb09aa1b744a2816d062a0bfc10c81d704db07b447741d781ce250433f84d7064e09b20cac187058225442a6894d0a9e252c2a8954712a5061e08a82c10636061c0ca82cd1226075c938818883af0b044ed81d7109215fc23d41d78ae60e441ca883d10aa16e40eb84af895e10ea2dcc2c107220e5c08e813d097a27a2166c1150636061c0f68195120e11d4953811d027a242ca5985b8832b17ac2f28195059a15e40f689070eee11d41c883950b3a21bc44388f510520d7c94c8436859b06542f585e50e620b041c88397072a244c4ed82cd132e1954059827f0876211c41787d906060c9c2bf880e859b0d7c16081d30a6a0b34160877309aa17be82689ba8bdb0e441ca84cd294d075e16080ad0166075c1af899689ab16041cb83930dce51044af41958bd604ec09e82c109aa27a44d88195080d135609e813b09aa04742f285ed03da242a2f6c57907220e5c25e8857110e1ddc27c859d090623ea26ac2c113b6274c26a89ac8bd7245c16081ed1405061e08a81870bd340cc95e85e7865e177606185dc8bcb0b042a8855b13b5178e404883d087505c60b38171014117769e88452830f045418d81870a4f4a9c09792e308a5062616085c313d215544ed41878582061c2a585270a5633dc82c81891405061e0c385d7825e04e4229418785820e5c1c9818713d227b44e985790bba073c208835f02ae1ddc4c984eb211249ca0c3c2c1030e280c4ed85d70bc30b041c883972516073c4d8835f0d82265c25d911924f1175e1608391072a02b406489970ba3039c32a89a508764db495d4187872217444ee85e1015a030c05c800d01ce47344d38a0b030e175a2f0c393072a10440ab847525a917462bc83970726177494581cf06be174443184eb02ae10422e8c391072e215c46784bb0d8226b42e8898a8bbb15e405680c30172032400680e7239a17744f0898f133a1ddc2efc22f0cfe09e413945dd8722174c4c3899b0eee175e42e8f071ec9174e1c883950caa10ec41788d50ba31ddc93945c38a9a153c4e94189858227a40c489b08637045418d85af84a6141ea5684c7825e114e07280e300590c6e08a830f0636113609e9033295a113218dc31b08a6131c485915d11f613563bb8406898f07b418d445383da245a18dc2c114060b0418d915d295a26c420389e9027a40cc226d2bd065e03049e893e30059101e2ab84f886370b040cac76f0ee6174450341898e620e441cb83950aae1b042294129801a473208ac2c1025224dc49081150a9a154449982f11271045616089370af213641cb839303121b74a6c844d1276101c49c8777072a0e5c43187310f8e0dfc2c7832506360c844358803119e4734a108115032a24ca08ac7450d76055c36e84f912561bec496938b03060b841828114880f113449d82c1126e0e4c1cb81890dba53643cb88890af20d8c26384070b39131e1b182c1126e0e4c1cb81890dba5364431885707221dbc96386bb09763984499444d858224dc1c9839703121b74a6c879711c2054a0c4c2c1126e0e5c1c9818929b21e5c470844d02a624ea226c2c1126e))) (q (q (ReplayFast.packedGroup 6 0x281c9a79446859b281c9a789a483df160c1608393072a026416689a4839307240f7807b00ea114209bc2c10062254409e8937028e04dc18ec4530ba90bee160876f0ee60b0c50342ef858200c41788950822b41a416c403180161664018409387621122018c031012625540f682fb11dd024e08a8031001607b447782810b1e47341bf894f2842038c0b285090a1e00b44a6894701260ecc12fc63d0343124c2104115806207ac490403183da0454018800b034227b448b85170a1224e40d589fa8343097c08a800b03420c74177432187220e4c187878500ba4b5c1e48fd2863b1dd42be87332552170c0f589310f0a11fa177c90b0a2e23aa0d0c25f022a002c17781a10642242c28a831d12050c8683d92a7088e0f3402e41a183424aa496b85c320f602b43ba857d0722165c07383210f0a386a190c73307220e5c1ca880909ae20f421b899c85df0454005878505dd097e08a800b04be27c428b8509127627fc0f681ab12390c761e4805c84bf002c01881150b9a097a177d27707220e4c83d938d0b323f4a139c0c101a200b212fca0b13da142417741158062002c178811513f6144449c9033257a0cbc0f685dd122d045605389cd0a360b6c49c4031801600c412f811503d624ec499850907aa24d208ac5990b2e07ac0f688eb29aa063c49381151261097e018800b04be07b41908273063a14241e585af05022472190c1ed001600c412f8185095240cc95e832109720ccc1e993510796143c246432183da118218ec5af121509ce4f089d3050214244eb425f8b2e16642c985510e620e441cb8395085a0454190864f09f20c7412f8809107a10dc05692bd251648dc21a877f04e6142492a89af13164afc1af93e684bf0c742c985990b2e13e42a883210c9e045421684c50a0e16cc2cc825f00a202fc09445079326266c2848281132913160f684c4863b164c2cc859709f215443988391072e0e542d680ad086e20f44178809063a1d1435d90810a0e16ce4f8850924aa27fc10189b28b5b164c2cc859709f2154408a92bd251610d4139850924aa0a044d74273a57a264c1af81cf027209cc0f681a105d70dfc17544f98aa20c843278115085a1cc41c88397072a233446a8809105e10dc05692bd251610d412f84f88a0f0e4427cc77f1c35097e95e923704bd10d64f889b309f2266a12fd28b086a097a27cc35f24fe0c6a21ac50906fe4b444d7877f010e1b042fb8e6e84bf4af44c9835f04be47340e7823702720032203c6550bd90c6e1c883970d82495488c84c08063002c018831b086a101c28785090ee2165c0f684b9022a13144e281a11326032404a84930215131684e9033257a179c47a44b993a617a448344078a1214443b889331262165c08a892729aa101a21ac31b0a1e1424288843503da12360d088eb12060ec481994ad257a4acc19680c10a7a1284a10802c886b16bc0c7893286370c6c4eb83cb886a032c1e54435a08207ac0f689350a0e243a18dc771086a0c6c46644358ee2165c08a899506be15441c88395086a10dc0569035039e15b44f2851724aa24d409d89ae886b1dc441e831b91b60c6c1e5c1ed121d0c861c88397072a10d441788d5063a1d1a18dc0e71eca26820d0c90f0a12242a018c03103420b6e819832d25a1068601887710afa06840b792d103560cb41b3837b04060c6c03a80ed0146075429b82db23250c6e3b8857d0a0a0b6e36e875911be233c92a81ed11f5011605181b727c60114016427383da242c0d5c5d7064106860058771072a165c1b681ed1216039c0d0403183d600c20d0c45b133d029e2c69379093a15b40d5903903a6133c0e886d3065a0ccc1d981a103ba029c03041ab8b1a127409b814725ca018401683cb08a106561178272822b19542d94031801607b447585970ee20db41ca80e708b624a2005c115032a00c418d81ab091a07ac00582db080f07b447542db8ee24b44196903303da242c203820311f5002e16d83210016249c257c35f20f1002e16d8253064224c43b8800a864305bc9688411066a0cb407281d329be028216dc7710afa1ccc08e84c500aa13e425782db0972215419088db0eb6131c073867f125113e609b8452898b047426284af026e051c22944c58722383425c44af8bae24ca246c7710afa12344eb84c5135e101c4f2856d095e24d40f4890f08ea1e8c4378994895f154484e84af257913163b8848d13ae15440f581ed126a243c9459353095f02b42e98994891b12340f58934891b45744d78407089a27921ecc3d90b3911fe83d80ad254e0e441cb8395258e49dc873864f1c36178a0d5c1ab063611fc0f5893888ff06ac018831b032a11fc18787750afa1ccc1c88397072a12bc246854f0b3a22144438809105210d432783c721ce3832257c475091b07ac498447fa54e06520d5c03106361dd40ca811503da11fc4fd890f24e212344f28475035511fe0b792d1066a0cb41bd9033095e04e4097847f08a623e2257d2a70822074c48b80c30a6e046c229447f87220e5c08e8139025e114c485854d098a3d9218dc031032a04541608393072a27dc27c893706364b441bd89a508fe280c83d80a30b0619fc23782d50f321dbc4718f6488ff0b0418d891325a20dec4d2827d065a40cc4f492d913761dcca5c820313610c6e16084af14061dcc23f89db0bca) (ReplayFast.packedGroup 6 0x4c0a8423f965e145c6844113804a044c11f445188a2099c0d7447f86c23982227c78506c219b422782ec88c714a403b446185e2138214ec7d3068a0dac117829d292d0ec6067802c82331ad408c83d6854b19cc3308036835f0a9452581af04fe2f0a0d7c3b1035e292c0f0822716890ec652582a504fa2f3a0d7ca4b035e07b40f08bac835f0a94525827f035e0ec42218a4b03da3132221c37b06be112404c808182ca04bc04043b1854a292c13e81ed19010a9615283b11496009c0f08bae85c70b8c47043b1854a0ec46884405850a51aa152c1af08a20a9415d83d1149610143b78773001e07845d844059496078452585891fd2110c0138bb1173a1e2c2969181084611dc4418b931e622e941d186791f1e1d343a586a2854b0a940f08a4a854b11445258405004e2dac5d887730b120a941ca8b9c886b155c2ad8cf2880b114452581f916d616d45ce84350f06161c1bf84052672038404391810b564ef400a80a9174a1a4c9dd8b930776096c5bc83a30bf21b047c64437874610da0a0c141037111461d88c068897026429e812f20950e761b6839c873f0dac1cf444986be52fa1e4d07524a906be0d78449165906be1e48449149606bc1e88b1c835f112c3b98b2f035e138c0f08aba8897078455d8567278a2b8c84f835f044e02fc06781d315ea000c1bf8395165d11260f38a4a88870db41b48cd4844f159c113443b9eca2ec2005c00b112510d63848b58880f08dc06f43d38aae1b04a4a43ab84f608bc181424186f619bc1ac823526d2466c9cc83ab01a6019c9e58240879b491c3a788ca87970d6c02643c994960ec40f38b2a853f233c39894a70e8614ac14f43b183da292a1cfc36918d10e761b58c84872f19e49a64395a8f6213c7b2439389961d121c8c165013101362b3842503a601341bb80a308850c863608285060e3d6408e93bd039d0c7e3d592dc863b0dcc18dc67f08ea3e9217dc787001d0bce05082f285df15a405b83b71eb50b36310921a841b08349ea41ef8ef207ba160c36108960ee4a7885f709550a462fb83b8808b18d402d400b8016079402241fd8df60de429e81fd2312461c343868300b651c401b41fd85224c2a0f8c6cb21ca1b4418b805b0dfa1c9a0f7c737262243941ae86d10a6e14d4332865b03e201dc19a86b90dd61a1c02d41cb862e0e7c9f886d70bf61c9ca19807704621a0c1ce91aa83130064332865b01371bf43798036808b002c160818913b601142ac855f13d2551c5014045858201140e5800b0136281c1b6873303820e5c1ca87cf11ca1d6c0f7867f134907be160800b03c2039c48941898582002c04d8a07038215740f08913008a135c07389a4808b072c160809b140e1ccc00581c107220e5c1ca876f0ee6280c0c489db0aba20243d9883d10aa01144d890e527d6193c4cb80b508750116005855d058207bc4cb82e905da15ac35d804513d107be005855d05820e441ca80b5117a10ec4f4864f0f6d0626160809b140e1dcc501876f03961ccc00581c1072e0e54aa3856f0cd627a477484a70ab226c435d88090311072e160809b0b06281a0c4c8550089026e160818913ee026c50191cd02ae1de42bf839707260e549a380e10dba19e42d484f083130b0404d8a0302931de416141378c8a423a068c68303f9026e3bf82c106fe163c32685b10df219e44fb800b0abe1cc40e0839707260e542bf85cf101d01160058391072e049c2604031919e49e2005c2c1006204dc4f48951008a41ec50185570696002c0e89041039e14d44ed835f06b6265c4d88655059a1b0427587490166233448987db01ce26941b58279013608bc109826b140e1dbc9c0400b858200c44a8804520f6280c09b89e9023a002c1bf8a0701a21dcc4d88135028a07ba005c11d058200c409b89e912a2011483d8a030aae002c18d89b1027604d40a2831d126d002e160803112a2011483d8a03026e27a4005876f0ee60bec50389f70b1e47349d893470a16021ca10933b21a643ac4e5863b286617dc20e4045808a047405682c1006204dc4f489510016072c49b85190a1a272c4fb814914060624190414980620b0409b89e9001614344fb89510aae079c17d8913019605244ed41cb858200c44a880450396047409b89e907220e5c82c89b1063e41344dd82ef1406155c36084c1244e0b62177c2c100622544022812f009a047405681370b9a0bbc503431f858200c44a88045039641644d8812f009a0474056813713d2163c50380d114060bbe0f78189858200c44f4895107220e5c1ca876f258e49dc35d864f0cd6276c0c4843b08c61302068c5570ee60c6a022c2c1006204dc4f48951254e280c2ab804513b615c412980d10182074c9b58913065e0cb44d883b10636049449b800d28320f22022c031058225449538a03015a04dc4f482ef0a6e0b344cb80c9019e02fc48981e7126e003418f833502360112166c55705820e441ca86550876211c41787d911aa49cc95d877305990bbe01882c112a24a9c501855707220e540e9936b06be26c44cb86c10caa133493c4137858200c44a88391072a15b41778a03026e0f2c48994d503a2094c4cb80ad13b617942e843cb858200c44a8856d026e0bbc50181e703a2074c49b80ad065e0cb41af93d10762265c1e489db0bca101a1e4d3e304e50ec607782c10ee6)) (q (ReplayFast.packedGroup 6 0x101a020c35f019201022dac0d10ef6105e17482ed0a6a14a420b86c90dd61a1c01b449f8d76127c96e45598b1e0dfc9db41118efe4d3c84840858222011c275810b0cd2197c34f869301090de62ce888510920e5c2194041a39a060c02081ce86eb1dfc1bc423b84760dd2295d41f039e04d422944fd89fa3062203c40721a9146e442888711b6233c4af8a5724e62a2227fc6e7249d13f69398c82897349744af44a588ea1752227c47506fb1b9c15542a992be3d945b141e98cca196c03240a7814e07ac28d81ed143905161a383451841036e27e8722814f05143b780a7094a146c0ec80db23d5029e28d81d9028a1dbc053837d03d247ac23082a8828b07ac28d844f07aa0512169c1ed142505162c680a706f605e400b80152842146c0ec81eb0a9e07b48f58a13144a52942bd842314460b4c32a9273119a235446d8849105e054c23492dd240a1b741e183dd015a13fc50d8145048614dc31e84b903a1146e07380a688c7118c16c44a389464c2a06dc3630ae641ec97192a71cc2036a26ac777176d0dd61ba913a898b2d449398b8a88c7118c3f944838a2a103a18fd2730caa02d418f4463905e4b72227c48309c110f65dd927317c10bce00b82f2886711d42da44198ef614aa15fc2bf0989105e3bc846283e31e140f844038f1650ca0e5c77f03950dc6286843284ab0dc412a436fa7d6113a136c77f04d907f63bd81fc820701a4081431b86fe0dba155c509083109560ac82548293158421e40fd85e2105a053c149014e0aac0f584791629029e0a482ab01fa166c0f281ed03d62adc5788b1f143a0fc457f80a707aa2c6c10e8b2081fb0aac0f281eb01fa2ada184c47d06110aae23a814884af154c2a78b6683ff153c2a68b1a831306243db41638926058a0a4c14903d607b42c692d901fa156425283d518de0c6c57c8af115f62854576857b07e22bac183828503fe2bcc24e856d014e095c07280e30002100a0ffc34b04b21b0492a8f5911a6235425987f1105e481442e82ab0c9e195405681ff04b62b6218dc3d503d6052407e84a525b207b418d8a1d16422c2458f83f11eca2bfc46f88e7060e233c4119255044a2c6ca6a8ade86374b641ea8c6f03d6052407e84a50ab207b426a831b144913562c684d50a360394071807b04860cb4061806180c2077228dc3f125b2146c18d84988a37054418d8b13160a2ca457486c1050a0d7c064927f1eb1135618d8b34894b1dbc3ba877705862cd207ed2d90b1a1cdc07e414983d6079455b8aaf06d6052455f877707aa0c6c560414983d607941b58ab702922b043ba831a844b0d1c112447b8b1a127497280e5020a090a0a8c34b09a9036e77480db02a10fc623d83f10186114a1f8c47b0247051422940fd8ae641ec97183f10a3602e4229806101fa129409183c70e1e140a1f8d07b06c615cc2e88ee91cc207641f8419386a6070414281928bab03c47b245d381e21d6a0a2c35b028a073a2e8c58d0e6e49dc2b9907b25c6048c07e84528a3707b43b781eb0a36285450e831b0efe28922e7c03b09090b4e5118a251426542450e418185a60604a8745c38cfe28fa145c371051516e633f8a6685170dcc533424b84960a2a2dac57b20610ade80990191f7a0adc7ec403d8676046c01e45b38096011c26745938b26140a2d6c5370a6a21c22d4c1bf21ce10722c9d22f09fd161e06c94148ab315442a78b1e8a5709b406880368a3b1b5431d872c8a370da41b58a6682ab15ec211847508d1052e306814a826f04dc0aa4507893a4ba227cc50309fe05cc37443af82de163428e40d381a60eba1d9c3b30839134602f84d089e311d454d44eb84ba096c029803c85eb1924055842a840b0dfc32f8669040a0bd4152c6910ed906ee2b986fd054a06ea271c38304b9136e18984da89c311d450e44cd899a4d8226bc53723dd13368f993ce85931c3c38b82c8821f4f6c08744cb8e460af439544c5800a504224cc49916260c1c582420b8416096a25cd0d9008e1072152c6f30e1e0a92256c4a30a051266185830d1921100e01a8548876346e40089076854b0a941e3416982e605a21c1c0bf07610c960b9850100de06da190c337284200f20bcc58d06f607740bc809882d305a4016430988ea2a72159c169025e06e2145c03d068109662bd8475081d07662c694f906be07641bd823503ba03a403080cf295e073a0ecc25903da07643b781eb0eea0b0c51241d983da0964a7c80d506be4b642c681eb142a287450c854f0612289439c837f0b9a4734a108a230642285c0ec93bd0af611d421181cf0566456432794a7119a2124235867905150c861bf8211143e17341908a2286130dac06a831b143907260e481d285430c241504259a9f21644140820903da09643b784b90e264b1c154c77708050966a7c82db01aa07b4a8682090dba112496c820325a20d9c19b816f05020d7c2c684cb015a02fc07694b700ea4f8c18287170e26140408e92c7093213141c18a4114a21ccc2be875911be20a412c87ef05520c9414287c708462a0a12cc1ff04b212b452344cb86be4532262c4c5151629cc5518a7f29722aa2262c57d0eb2239c4118a41068a0e341838a428973112414093f3296e04bc01680a320f64632104c44902de1414104919300ea14dc01680a3206912a603a802c87b30f6496e448d803e) (q (ReplayFast.packedGroup 6 0x704093842302ea31ac16c87ed0be60ebc64041758cfe0ebc2c184230e660d14127828505b211843f687f319ce05d4417822d206e10da127c423197633441d1824e84a307041a28cd91a1a33bc1428307024e0e8c15687ed0fe61fd4417883f086e1304056852f28d1093e24d85f304a108f68508b4684571fb43fa81750f3608b481b88b68073039c01c8bd083272064a274039978a07140c98413069215740e0803904561ccc1b58279045e02d43c28bdf062e4394327824f0fa21f5c141879b074a08f2209cb4725562f7a115cc5319660d749558bb5016a1e1418b86d121ca3984a19864f1a1a33bc95d87d7103210da0c9cbc5068a08ac1b581c5007209e41178413038202d4606873317d60a140c987d10c9e1edc60043998cfe0e62218c05f036d104e5a38345052a15cc1b181d320f64b0c08e80ad0d76531414b82d917d50bfe16c8297845e09e43f987ef0faa20741278413044908ae0e2803904560a5c17f8c2706531e142eb42ff83820dac13c822f05fe1ccc3c285d703d2329c82692d90aee32b424d867f208614ca17fccb3053b0a24188829c852f0dac14b8c53209a4b642bb8c4d0cfe0bfc623878503d10bfe21187330aba0704093849b0be61f1c3d9885511be212c45b875d08d611bc21884df09790a5e2ae836b04f208bc05a8c0d0e660a5c3ee92a4853b0ddc9a2429784f20d240e087b5053a071a115c1c5045605c45ad422b86d600e413c822f02e22ed4072904d02da15dc18084230cfe1b74428831505fe11cc1158b9525de02542d493d883d30c543db81e928e505c62b9836303a641ec223808d02e100e60fe8039183612ec2e68b6d18d61dec8e6934702ae1b7425b819718f900e614b81fd27361dec01c8c330b9a2d6c14091cd268e038462681570dba19e4211857f032e311c24d84ff0aba070442287fb0ffe1f1c3f08329071609aa27fc1ef184d00e614b81fd273609e411785cd00721dec0f7858f050247341bf934701c250840438423195a038c0b290eb0cf200b431d857f012221442388473083e325a01cc2790ef613fc05a8389032e00e466580e1117a19e479140398b1e47341bf934702ae1b7401c44ff84f21dec5c491cd268e03840ab86dd0cf221148149174852f1dec0fe829718d6306c2e691cd268e2db40ab86dd032e31f425b84bb83de317a25bc845281e22f214bc1ef0ef607f42e693fb052e309c6478279298a17b214bc77b03fa17349fd939b178a09e411784b70aba02d425d881d044a37b414b44bb838209e43da81c71bda0a7225bcb89060e17b214fc34b060e0a7ca9744618e66126c770916e88bb0db48224171862a05c40de440ba09a15dc96643f382de06f21e6d08705c10ec61c583b0867f0cfc7d343b187123df219fc3851f8d0c8e1188317012a413a01cc279108a00e43fe8679103e16c43b78224826304c409f802c86070c8c65942fb8ace0fca15fc4230be623320e2cad30c02071450e81e1004e2ada0e2c78b23020bec55a85890222220c2f785f706da0e8c13385f10ee60c0c0e2845125b2230c2d5847108460afc0f0845d067e2aba15fc78b0b5611c446192d92302162444185f7074604442f7877306060db415f833f86f608d47d283b10cf216b49cf42bf88461dcc2d5847106da116c50a41c58f1646042c488830bee0e8c08885ef0ee60c0c2aa850b08460f1423981c503c21174557837b0b8a07720e2c49b0e66283c15f81c1038a17cc2db42bf941e070424d85810ee61ccc40482290f66215446f88b70976257c50b86bb057e17e2181c0dd09fe181477b865529e23c2217dd1810f16159c461845108c2162408884b7110611c41e682fb06061dcc2c0833f06be089c0268603084611742f38aed15e6497c3e28ad0867f0cfc211845d278a2b645708add01d60e8c1e290ab1fa50cfe2ad8a13143e286c32a9273074603e2181ca2516522c6424d857f06062ba484f80ad086e45ac19f43038846156c398865504fe02cc9c2923b108e0c9c3ec830285f70f345938b1714460bec2f28ae706be102c02684371622521c41e45e58e66108c58b83c50746155451180b30bca10dc075883d215638142f944618f121182302caad03c2284a301ca1b072a2bba17dcb3505f617ba300d07315a517ee32a85fb24e517fe41f87d68bfb507493945fba6fa23522f6c5ed221d17e650c81e1156517de50f81e1157117ce2bf92b88be32afc0f08a228bdf28940f08ac0886f15542118473086d0f3e2bf842308e60f3a030c58d00c103d60e088bd093603d22f6c81b0fb61fe418d45eba0f6193c05694588bcf2bb43738af48bcb288ca4c8af88bc718ec33486aa826b0d6c9b581350bc302840ea4477884611dc2bf88508bbb21a43f145db860e2aca122d52d031a091227fc4ff016602c455644ff941e02d4509440b815a02c484f8abe85930d44205421186be0842086c777194503fe1ad873906fe163c02091cd28424e2c0c1810d01fe03cc13880e105921db2091d1cd01ca05dc050812282b3257c0ac84fe8b8f11e45c7441781a2105a089c1590dce418a06fc05d0b8e0d8c39b837701ce4a9c08980fc80f70394071807b0486013c19780c30142037c8b445d786ba1b448728313051250e2295c3a31e29101e1af80c90a550afe1ac837706260a2491e9455058e4f749ed82bf00ca) (ReplayFast.packedGroup 6 0x7945af8ba304f21e143688317275e50cc5d5950b071e2e62011d3ff03ca0d74955878503e21b4477490e5062e4ebc2a5864f2866542c0118b5716b2142425e40238f0a0d1c13c822f1eca12f446f85970fa61cb4031824d00460ada01ec1e5280607ac555401b832a03ec00d8775080e079426a401b81f606540f28207003602e45a5401b80360d6418b8f6511be233c15c864f017600f225ec57d1eca2394421859d08ea171a00dc01b053615f405c8ba1175e3d9433f8475084601944718b8b0f3208b42338b97094f0f0c21dc493073302549f7420783ca07ac07d8195080e2aaa00dc35907324b44062820700350e5e154843a817702ec062800d037206f40468130853703341ac866f007903ee0ca81eb03ca03ec3ba877709aa02e459a40fb81f60a6c05c832b83ca2d2a14dc0fb03ca0cac15180b9027e2d649d78b570a120c5c2a8857d0752237c47288cf10860a6c2ce86bb08e211e45a98095072d111621d844517390ea60a983a905510cae05c82a316b903ee0f281eb01f62ba459a8ac107e24de42178b2f16520cac59040fb83ca07ac2be80fb0aa20a8c55683f126f210bc5718ae115be10a628484a4882f1e5c9a442a3845e09e421440fb8afa2afc1f8835b26f219d467b9507094a2c7a05cd0592516030c05c80fa827f0e6409f82a2872f18f420f93d921d606f2151c39902de02440db41efa88645820cac41703da0794151819514ca4aac5154195854607940f6841703de28b42e68a7f0cfe06541c38a54832b1dd42be8279032907be9f592ab03ca07b4514839703de28ea1cbc22f04f215f43ba92cc854707940f68417054629c45328a2b0eee0c5c8ae820326f211bc53581af14da294c195c50903450a8e0f281ed082e0cac0ec81af072e29f4516835f0892129c53f873906fe163c9dc80812842092c15144a7a13a29e428480d514ee1ddc2a8857909490e5e18b846f29f10cae1b581e503da105c1958a7d14aa28b43bb8279094e29fc25d8a7724e623343ed839722e912ee8e681650502163c39c8571089a0854055854907ae12de2e08086894f08bc13c857d14fa1ddc966432b83da105c18b84a7096e4574945905929f614d49de928b015a457419a837f21c62aa45319505153a1aec19544b783da0dac0f28a29147609e41178281239a06bc0ab8317010e4d340e5877f0c7649f433c8a350dba09ac2ee9348894f105c25384b720b214d41ad928b062e4ef419a9252896f07b40f28775147228a42e78a32894f1dd42be81ed03ca45742ef8a2888ff0c3ca5243a796be257c5a8406586b20c5c1bb8289074e4f6c9ee806488df04ec94580cf017e0034a3281b4887f2a8c4af8a84886f46940df44298afa4b3220bc1ed03d628421d6c20104490e9624780cd0cde0eb4172414f8e720dfc0709347029e473217cc493083d0bb62b485a482f705ec12a80b68583123ca68424fa30a093a0b3c16728ed0ab632793cc846f0ddc21f422b865e046a0bad09718a1053e13894c682433b3ca7983e91d79026e02a83bc807300e4aa0809a800f001c17c409b80724fac01c838701360e9401c8785096a19b40b182c1013606141c3814f0242077c5cf8ba7172a1464295409b8072550401c93eb013500f612d825d040e0cdc11b800d03ba14f407281310079026e20b80390f0a19b4174853702c60dbc300809b02ea328462f8c8f192e19fc11683af195905d601c836f0136105c1b6878505da1aec25a90a10cda1ccc1b0834502ea2e7c6618cf503820c1c142812704560ab220bc0390f0a0ba429a904d0c01026e01c954101350e66047845281f7003429b853503ba0cd4072845301f6046a04dc0390f0a4fac1b78417196605d4680403981364ffc01c81df0731044e2c081128733026ca018b4685ff19fc11640f381e64a9a0f4c279045e17aa04dcbc517be1e1404d8185069a10a49388189032e551c0f482ff01ce2f441178175173e33ec66181c1073110a63c2809b085215bc187866b086e49ec03b84a7065e0cb435d8455273630345e88733069a08bc5a381c117d60a143d887f105b2049c6004455862a4d12214c09b030a00e601c8bfa8827039c5e840d1a052211203bc56f0f0a19ac25386c924f60cb433880d100ee50bc01b42ff8136061401c8d0084ab0a3c099916881370954214825501360e94581409b84aa104c17f8285060e18040ef84550312065c5d68bb522aa19fc04d445581361804090814f060e09e418c8f1085ff2c3c0ef8b888137039c5b6405b8cb6199402d809b094509562098785061e4b0c17886010d7609546138c33187e311c1a2830d050a04942aa82ad0fea20fca4d85d11899095607392c30d764b04327830f0c020bc43c284130b9a1744953907b023a02b412a8c5f1942329c65692bb0aaa17fc9624255869a0c3417f845505b21fb414b87f904aa320222acc6b1996330c66892bb0aaa17fca4d42ff869a322417f8cd8886f1e142b7866b091e19c42cf84a688532b940ef8b5a8827037c56981df168d0ede13c8bd0874b077c5bd423d816e08f21a4cbdf050a2faa128c48924d1093e3b4928508b108f622a8457076e10a4016417580720d8433681c50f0a11fc0b1841705d20bb429b85350a961aec11e904d273609440ba8ccb18fa338433f822d075e3412116d16f109e0f3a0bac7332736))))) (q (q (q (ReplayFast.packedGroup 6 0xd345b38b8304f20c1c88744f5813a13a61b284e18efe053a26fc50908a113160f68a34816f02dca7c42a383da28b20dac16d037a4d14048828f08a502de0f280b6805f142401740b7816e039c00d84c5209a4b649dc816d0aee06d41518b5709aa2eaa151d3b91696135410e82a289ab08bc13c840a836b2dbc5b48b6b0a12126c2078029062a11e408e81b5012a2d92262c0b701ce006c0f98b4b167213147b244c784f252e2262c8e7098a208c5ab84bd1709131646f88e7119e208c92a82a3171612f618382248333142420740b783ca01dc0738199209a0394247866b246a02dc1c7c28f05a70ddc22a419981ce31bc5a58199167207a613c8b3683332cf400d8345060e0e3440d88db050e19fc59c41318b3a43dc2848b92813b04c42a9854d0a9e066404e81eb156e4de458d409d852a066400d80e701390666098854b20b212e40f6951e826304c425c91eb26f202740f580a705a60e3c2bd8451033217340f68a1f143a07a4511419983da12e4098809d014e11440f5857b071e0b4c8f59379143e2874512850910de0aac51186e70332286204ed1eb052a027400d4131826212e614a84b781ce006a151c1e516b9022604484fa826304c48ae928b062e0a5400d91a5054504c614a801b275e4d3c14a801b06f64b4422881310a1210f60f684b682630a5400d837b25a210f42208451062e03c4233895f0dce23843cb84b92692055c07480eb026112e623e84b783ca28d2078c57901e2119a253c42b0ae9119e0f281ed145d11060f681e514750b8e171895e851b1dfc958404586ba1e1436884f50a6e12ac392828d00890a8e07480eb054510f6144816d0622509c0748131826206e2163d3e1013109162628b82847f1ddc59641a58eea2cba086c10d047d066636883c706ba0a2418982c70bea0c4c14486d106ba4e9a080c2710201047e2b8917d023d0636a968245031a06940cc4417a14a486a1f3c3e71fe50ea683a81528733040ca2842cb94b20b2a1c7c47d09c10df62c8847d1e86291203cc079040d0d662e085bd0e190ca613d917485df14542ea42b98afa11e42ea41fb83d62c7201ec48f019a00f404a81fa856f18f417c42a3826206fa135d3eb065103c6078895e83d314244374195a91e06520edc48f03d1073e224835f01024134a228321039e0d0425b81da84af510c2204207859a43243b64195815200b20b8c4790a1e1672086c5110a122ca200dc10d00360654103825718b205c4631837f0b1e0a048e6942118ba05940f28b610b9a09340508c6118224af43bb81a30a12316a0b8c7750036043412b8c59040e06540f28b610356093462e8c1108ea09ac63082f102e2316c1be8c5684d71dd4086801b032a068c2428509119a316c46d807b05ae315a12bc01b021a065410385af03ca2d82103c10d003607ac57541e98196094c175819f808e042a086c01b032a067c0f491cd02ae0a041b581e504ae09ac3b7877701c24d1c33c86dd021a0a8c2e6824d185215ec23a8423040d0a8e5bc8b7d0866065c426841716ed043608685cd16e909ae0f2826b08ea15ec2a791cd01c60034048837f0b1e50841408087269a18ec33c90c905f210cc4258799119e222c2ce82a30b9a093421e42a396f2143c5b9426b97b6095e2d7877f074a01dc106c365029d07ce8e680e3001a02440b2837f0b1e50840c8c0b7032107a61068195033e006c0f487750eee329465a81e516fe4b04126907b0c9e30ac05692bb26da4b720f4c20d033e006c0ca81e503e6095c5f1857b1eca237c47287d310ae210c135854f08ea16740f482a3214212d45bc850916ed0a8e5a78c2524e2142461141e9967607a4960426b96ea327c93892a72586327408e86bb0a9a142483241f384ae09ac12b857b16fe32946578cb5049a11d4615886f02a2142428783051956326c09e81f284d715ec7b2867f11c61e64135824d16ea2de423a8423079e119c2538b7284d73d9446f88cf087a2f6a12bc1ab16fe0c745ba424d895e1124263420d832a067c00d85af041a1dd40f28b7e841b06540cf85af00360e940f28b4f05462dfa0f8c0e501c64f4402f82ef08a5067e00d8195033e07c405381eb15fe2c042bc934d276619e423a8423041a0794558420d86d6010456d820784f2172a0f8c19f004606520cfc01b033e07ac5828aff0eea0c720cfc1e50036067c3ba877716fe0c3c65a419f83ca006c1b581eb160a2ac406a8f650cfe2b6c07fc8e304f208bc3f0826a807b0334337951505c9006e00d819503e2081c01e80b904ae0a7419180bb03ca2dac5b38b6316d22dc42bc85090eea12e201ec20703ca00f407f819e807b07ac5578af115f64de43ba803d080e500c56c81a315f1081e09f80a683e3006c0ca81f1027e079405d8317085e2dac5b88775075223843cb829d085e2d8c373857b0536123c9d78b690a12126c56884e916ca0f0c1cc40bb86fe163c05d41f1832a10bc00d81e5033f07ac557403d807a144428b8c7a807b2bcc2848af48037065401e801a81ff048c07f40fb83d6079455f403d8b1e0dfc01e80bba39a50840718131001a021c18b820c807b008c0f580a7276603fc0f28aaa8047123c043877f0c76199c355401b80364fac01e92ab06ba008c3b787750db249ec0f28ba317561b4418b94332a162e641d1819e804700f4955802327fe) (ReplayFast.packedGroup 6 0xa3c05b80290b9a4ee405080e7003647340b2845306fe163ca1082f3068604e410f8297034630ba14bc30702a22f02147c0b700524ee404680a101ce006c8e6816508a60dfc2c7942105e60d0c09c8c3d052e32fa10fcc49052e333209cc0e7179a028605e80b7005202348e6815727720a042e680a108a204e400d821f0a1215e42a6847d09aa0a3a10fc5090af2006c2a6847d09aa103c63c4139816e00a414080a108a247349dc80bd011a055c2e685090af2006c2a6813909aa2a6c5418a5b297104e65388a53034629aa050c0b70052173414093b9011a02f400d80a1043e0dfc2c79421239a059422982f3068604e4048829924aa236441181bf060a08945e1429999a6313c14bc30704f208ae3bf85ec843f15346348c751906306418383db09fa108c23a865504b212cc90640a1845614242bc80b7005247340b2845301220dfc2c79421014202f400d854d011a055c9dc85cd09aa087c147c54d0b3a103c4488c41198a0a2e41184bc845715e405b8029239a0594229809106fe163ca1080a1017a006c2a6808d02ae173426a85090af231e4207821f88e2042a05ed34f005102362d7812f097500a60f680bd005202345518a5d14da03fe1b98f650cfe03fa0ebd3c5185d02f60f6808d005202dc0978069017a020c2288a5d152e2a8424288cd11b6074421f416194f2308c64e93c5195102f65518d0f18964f1467c4069825e5292014c08d016e087c03480bd045600a422880b725a20cb49ce853706da006c2be91930dba1d6446f88cf24aa07b4538831d153500a6014847d0a12006c2be854d0b3a103c44288db12be075c826816d06ee0c5429a939d065e058417e41d798da0a5c61a40298a12006c014828f06ee13c41e481d6845702dc04680692949075e145895f0b720a1a05ec069043e023405e80b7010611441bd81ed00510746826816d062a075c29a813905320742014c49b0a1208ac15184f124aa00a4466811d11b6257c23a8a83062a52a2151c509045615f42a6859d081e2a6c28d82ab209a05b418a86dd0a6a430c9ce422b813a295453b81a314f902f605e80b680d3023405b809d0ae204bc11592d1291e0cb40ea827300d201d4968832d02de06141f9850524de1c64a6b94cb1f463cec75193431f2d08ae11580b7043e023422881ed09361424097801b0ae215f414782a306fa047401485df14c10df6238812f2082458c034807527de0df2151c01b0a12126c53892550052233408e88db03a6257c197832d08aa299a147c57d0a9a103c2ea8a7084570c3c05b412fa95a0e441bd809903ba04bc040853d0455087e04681ed14a1075e826816d0895023605b80e70b5e02340eb8c4b182e0c7461e41d783ae039c00d85af0356087c6648c7b19e60c1c1cb81511a0d087e0eb80e7003616bc5e6828f0546333c65f821f19990a8e13c8345060e061c687815119f10a3e117827901ce075c00d8345254e41ec08e80ad03420a8c667408d816e06ac0468bc30a9a075c073801b0af616bc284828f0876153421e8f650baa237c23a88cf24aa310221ecc5504b2310a21dc5af0af6075c21e80e700364a9c83d811d015a10ea21ecc37094a30b221dcbbf08ea167444387ef1052127c16c428f983a30542278c12811b02dc0eb80e7003606ac046828f072e10ec66a821d19a510ee13c8307297208941008d14872f08bc13c80e703ae006c1a281ab254e41ec08e80ad03423354151cf6511be1f4c9f692c0851f06ac0738bce811b075c073801b0af616bc284849b011a0a3c15182978a9a0e5c23a81a3052d0e5e663821d19890a8e13c85090a9a0d14183818729720894681925b10410a5e2ea8cda851f1534953907b023a02b496192c10d76193c25f85ff257506861178279068a0c1c14b822505b2207435d87d327da0f1a046c1d701ce006c2bd85af011a14240d08c67034631b20d0c509034209645e541a19916113c63c408d893614242a681d701ce006c2d792a720f64b5c961805d023a111c35d8635011a12fc0d0885f10ae1e7444382d90b3a11e463241d781ce41340728377062a14d49a2832f051e17820dac39705522daa0a5c36b06da2dc2078c377036902de0f2814b098a03c400d80b7029647340ab82812772114423382a303ae13d2151d34910d6200c42240f1816e516c27a40b7816e052c21e40b783ca052c05b81ed088228cc078831d145503c62be8733029607b405b8a33013a0a8ca81808309be292c12c8475084628e4155859d01e222140b688490be61e140aa84e71b45052e0f2843b0296039c00d93b9016e2e6c5ab8b69170a0d3413c830702a217b43bd8ba8887707940a580e700360a049dc80b72a0610ec5b58b8716b20d3413c8307297217b43bd8bae887715ec9dc91cd02ae10ec26ac50908ea108c2ce88851092218423593e5269110ee00d834516ce2d545c18279060e52e42f6877b1741052e0f2814b16850b4613c8187860e11720a5c1e5016e540c07384fb25b2052c5d88b9d063a2daa0a5d04d0aee05b425b8509030e13fc0a584d508ea2d9a0a5c7330a120b442ce840f110a0aac36f85d510922d9c5b78155084617cc3c283c50296368a0c3cba308ea108c2ce88851092061c1e183c508762e6227dc0b701ce12dc5a58b3909f6144618e8b5489f7080418e84fa89ff2d542528b4c89f7)) (q (ReplayFast.packedGroup 6 0x68409b81a315e904de0f5857b02f604dc1ec41a183d611d40a5caf11612068456f4137814e07ac284810d068a2bcc57082d11615045608a803d03d6052c05381630af205ec0fd813706f107ee0b1850903ca2ae20d1cae303422c320c4c1e51559058e0f28aba8297079455b413181ce04c20a2c1eb15e22be456c8433214e49ca098c1310036051401e80a70ada1ce48e6807b0b1e0dfc9c580e50736090c3a9934c828b00f40f591cd02ae050c0f281eb156e07ac2c7836b269a0dd43bf867915664d1c2198307050a1b741e6414383ca2aba098c131022a006c01e81eb02a601ec178814316422ba457d8b35093205420a1c03d0286054c0f5814b15e22b7c0a282d11611052e01e831d014e07ac57c8ad90bce0ea49394143814e07ac57a8ae3165a068c1ce8b0d045e195413c829e826f0794099c475156d04c6a6a811583ca00f40f58ab715820c7455740c588ea11e466e40b786de002a006c10b01c60394062800d086100f60f2800b049a00f203ec2e50536062201ec00b007a012604391cd01ca038c3348165001a0124105403d8016039c01e809504be124c31e82b7021601d406680c5009205940db813307824e348b2403d967e0454073800b096e00f45a58b491682024c02c8b39167a2d0c33f822d016e2d1201ec66f05ca062401e80cd091e44a486e807d0286150a08ac00b0cda1e140b1857b001619b41b0878509561b2484785350a6e43d429495412a064fac1b78137047200dc31a86ab0d4611c433c861b03f604545a583730eb6238c4728799108613e40988b91079e2e9208acb71022a052c2e941fb8af6540c5b38ba317360bbc5c741f1a242237a049c57b012504b62d7812c83c71b9c17141d7a6a611ba0dac569047905662c08158834f155c1ed4041849a0102014c54f0051047e9bc811e8347029c0fd4189874a0b020c3c589042105ee0ff81c482e3039c14e415d8de6128a0aac01b18bd054e14a801a826f0d84a45411596d214545b240a3822a0da4aa2409d812a18f490d82f8812711e424140298af64962005c09306fe163c005802901460b9c04e412da57a04bc9de4109854a4d1a051d34f012502860b69466812707b405080290146002c22882db012611d40f28a328127028401480a3001611442c6816f236e1b7424e85010786024c2be92d101060d9c3ac88e30f3211b433f815514d5024e00580a10146114401482db021204b40f18092825b002c0518451031200a2084c0a3001600a452582db0881028e0f680a101460272078c285060e504a051c029001613642c880a3257a18f48198331065a13640f791a522c2105c1d940a3a57a514c09e84972156028c8d2916102120144269871f02ba291205ec13d0ada464426786d32a610286014844d013b002ca7c409396be2e8c9e28bb680bf026409981b8803317a400c400b801600a42f4809d0033065c274400b8126017c00c800b005200b42f48059198230c418f8b868127079400c80e700be002c014873f0bd201645c68245119a236c154405f805200b400580190126039c2f481e516b211145b5402d81ca038c02f816f08ca02da00cc1e5003200a405e80590bd22e1c0c48b8a8033002c05e802d03ca00a402c85e900322d4202cc0e700b1006601485e9068e039c02c8b6317162e0c13c86cf0a9e00643c286dd02a6239c41180a1221e0c14a19402d817a00a42f4802d04c601640f28b8c817b002c04980f1025a079401485e901ce144405e412d83ca024c07884b700520c1c07383ad017b17a45b580bd16dd03c6014809303ca17a45d88bb7017b1634968816f093a14048c980b709ba1cdc2b5832d026e1522049c0290bd2024c131801b017a07941a281e9030d02f601481e50bd22d2a049c0e703ca2ce202cc31501e100b601480e7191649c402c400b813a00a401685af0016024c05e81e5170d02f609685af013a00a4073801b005a02f4398800b012605840b881e516b105c6142837302e207040d34171836a0a2c473416183ca2ec2096c0290126002c07385af03ca2daa049c0b70912075a005c09d005200b405e855101ce006c2d7816102e2002c0508095012502860f280a11701002e247837306a21544398842d050a1b9c4af88df11c2233c3fe87470e8a0e4c35f86bd05a205ec0e0812d0f2208cc32c88a70016086c18382de82f702845a9417182c200a404e80e7003600b405e83510b5e07942bc84d90aa206d446f88e5119e210c3a387450c9e1aec128817116c905860f285af169501660f28b70805b15a482680e502da14fc071817b04aa093c016805f0122016209bc621026d02f62d7802901ce006c05e8161091e53b40eb81a303ca2eba0ebd2d1066a07c20d1c1a303ca2d741688b8a834707945db416181ce16bc0f28b6e817b551c01440b7893a0eba050c50f057101e61a281868053058405b802900f2023405093b9017a087c0d181d7051e0d4418381510efe297413e85ec851f07b4536421f8b9a31fc624834d043d075e0eb8a84834707b454b416180f2028405b8029011a173404e816080f3028405b8029011a4ee414085cd01ce006c03c8c4518f633cc6838cc902730c1c0a84079816e00a41bf858f284247340b2845305e60d0c04880e700360a0403c80a12772173409c821f051e068c28780870c760be414b8cb68347) (q (ReplayFast.packedGroup 6 0x9c00c4029845e1cc42ad8655016650c41d587d10d761f5c298819309a5006e0058bea80332934005c01903ca07ac005801b005e00f40738aaf0402079401e81eb0016006c0148abb01ce2abc25c8ab125b2042400c8085044a01840c4403d803612dc00d80e7007a006400d808500be063c00c801b010a0354017857d001607ac57985df15c1017e017801b001607ac00c92550d82233446988db0fe23d9403b403d8032006c04280d5014200bc2be800b03d62b9c0738130805f00a400c801b010a002c0f581e501be2b0459780a1085e094c0c792d9166a2c1408e8b29162612640d34029803200bc00dc1eb001607b4508400b83da079406f8019001600f40ec8a4b00360334a8f8a3b016e28e402f8a2d00ca28bc16b88df119e501435d8317279200a428482c7146900a606681ed003200f40f280b71472037c51d800b03b2292c00d805f145a019451782d711ca210c01482411465017e06681ed003200f40f280b71472037c51d951f0036002c0ec8a4b012628d402f8a2f05ae0a1418388df2826233c0ab94050d7603a2049c0cd003200f40f681e5016e28e406f8a3b06da002c0ec8a4b0a12024c12c925501f628c451988cd08e2236c143863d27f102de00c80b70035033608a801b803200f4a7c80cd003607b400c803d00160764525909d01aa034c5368a6b0a120962069c0190016035484e81ed007a04dc00c80d3019a087400d40d3819a006c0f68019007a002c0ec8a4b03ca037c51d909d01aa2a8c18480fa819b07b400c803d00160764525857903ca0334069951f147228ac1b093fd096a28cc2148a3481a703340f68019007a002c0ec8a4b0af2427406a83872a1a29c45508429153503360f68019007a002c0f280df15520e1c51d4061891e0334337875101a6038c030413781be00645518a6d063a2a5a074c37b03ba03a4075853d0a6a1342099c32d03b9045600c84430015017e18a816d0282017a084c30d0bb5029e3c280a681fb05b47ab40dfa69e037c00d40cb865e032a06fc1eb01be006407e91eb005e0f540b140fd81be006401e94f881f715e400c819881bf006406f81db0109037e088837f0b1e0a5439c80190016110c0e740a18032045204ec10904b901de00c802f010a050c57a825325b2047416c8aec803307b403b809d0032500c0f280a080ef02748c7401980ee00643ba8a7e80af015c2438456813b01dc3b7868b003501de03b809d070e00643b782172949027604e918e819709cc0ea40a7814e0b5203bc09d00ed029e01280fc814300643ba8a3a81030d7ca1084490102092a04ec09d0032044204ec76f05860064a7c8019052a16640c287390ede1a2c043837f028a47342e0863b0ab20284a21834106be535c107809d07123dea04ed1a31f3a3a7c7c993431e71016e17a85488033016c3ba80190655016e02d809d014e032c247818f208245f433a832d033e018204ec01900b606ac03bc7750655016e03b80190eea07ac0d2805b0a4e058202dc7770eea345200cd34f00ee1dbc00c809d00b607ac2e68162813b1dbc161801900ee07ac11f40198032006a02dc26d257e0cd4196815d00b60d3c20c401980ee054c39c876f058601240f993b30b1e4d1c0708019239a1b7433c82f502ae0594943854903ca16542cd809d0ae62dac5ac8b9d073e07a409b409d813a1ddc669409d8eee211467e87ff0f3210ca03bc77500ee027419540c5862e092203bc0df013a1dbc07d945b0b6a01dc0cb81fd03ca07ac00d8579155e2ae40998aad06d6142413c80c481f7027406f877701f5037e06f8077013a07f42da945b0ede16642cd838b03ca0e042bc801b018b47340ab80e10cf24d1c36e814b108a2d445c18b63045e108c062414b8ffe20043cc886909d9051616693468273124c31e8095056e117c21085e32902432206fc76f0d1602743b7801b00920a54106409d813a1dbc10b813903d615cc17492770c9e4b1c35d80e70296006c3ba8b2101be0514589414b8a4e02720a2d2a7023a41ec0568462827302743b794c0818b038433c8850813b463c0ed809d0eee07ac56a409d8eee039c2bc84d90ede4d348e693470bd2093433c868702ae1b7404e9535018a0e041c58139078a13bc969846c827333746398c3b026f108c2e540bd817a4af2017c1eb005d04569548084805f12dc14a8085005e01dc3bf83a503b60832017c0e7022a0214129811d01aa15e401e8137005e063c5708af30bbe2ca209bd2a901aa2cd457381318bbe2be208ac0e7007a0a542bc8143022a062401e81e50bbe2b0208ac3a5010904363bf85e3010d021607381310036045408685cd007a054c05381eb010a04dc5718af5165a2c8c13c94b927662c3209bc03d014e054c04285cd03d64ecc9a68679028a04dc58d8b1f1612131c56f4137a39a055c01e81eb0af605ec09b847503f614245708139161504de26a8b26810b03948e684af01920d7c020808522cd043601e81eb003604dc053810d15ea2cb4591821d165d043600d8137034600f40f5857b021a2bc459085df15bd043601e81eb0af6052c086847503f5043601e80a703d614240d0810c83f7103c4378ae0834700f40f584af023a068c58d802f163d068e0a5802f1652068618e8af282972be418e8b34826f41ec95390a1015a047401e80a703d6037c960864f0296) (ReplayFast.packedGroup 6 0x17c682840519a1017e3b9805e8127002c5a3400d801641cc01c8c0b001a41cc02c800b181a002c1a58773010a301c00584130016006c1688bfb00fa2f12006d073001a0236005803918150036005907300b253140738c0d0016160c603800b0ee601640468095012631ac24985fd001a306a049c00b012a1dcc0a88bc509260032046c773011a002c6358c710846257c1e2847311c61e64234408d80162fac17f8bf2810b002c5ef406f884617cc3f68354807b002c03b80d1154a00a4228808d153201bc0498aa70ee6021401e409380520a04228408d801601dc0148451011a0a04553408d801601dc01484510102297c0688aa50ee649cc042c8cd11b63d940418a6e80df04f49e7849d20664af411180cb065e030405b81b1252a0bb4389806f0a0901de014845105f600a4228828100160344014845101024b6416d92d101064e6ca47832d012602142b881d504e652dc03b83050dba0232042c08100521144041809325a20cb416d816f25b203449ce84d70dba034c04280cd0016035c3b98d010e12322206bc00b19fe345ca4c8c86810b002c9cd808481a7002c96c94c481a3020423f40cd801605d2065d4ad036e41040608168816f15b409e849d257a16cc26682b3037205cc13940a380164e8a049c09300164e82050c00b17e5024e0058a5f04f229ba040c44300160d7c819802908a2020436e86f903761c0401392d106ce024c18280192712023604e918d011902760058c0a812700a4228808101ae4b4419b948f06be52dc2714085810a02361a5838d1036236c9fb800b191232cc68694b919b102160058c871a2e50ac67f408180520824228407782e601d4282403d801629ec01e8aa480e74dec01b406d8b86294202bc345014500a6014813b062e015c945915d086d01a63b9845c80631dcc4af402f878a142c7fd4029804e002c014803100d24d3c6598773005e32c2034c0310052002c53d8443025e01a46138ca1278a32c202fc00b06a22fac600805f181901960058beb181a17f45fd405f8d82155c0304031805200c439f805f269e463202fc05f006200a400c812f0016110c9a780651986340461f827f00f1019600593c51789017e0e8802880af110c01440318016302c014802f888601a2014c027001600a40178155062e4aac8ae9059190e31dc29a854b209a075c9e18c6b18363224373939b069619542c08773299a1d62017c02f00620c5c8ae928b03ae416405685350a964f0c02b805f00ca1aec9fa90e280cb0d2c13e806d0ee601dc030d41d0e89017e0058aa71532297c3b985fa80af002c8ae92ab154a33fc62894991a2d00c6005802f005229ec0188cb300ae32c43b9805f25c2309a02fc00b01aa0e546504057801600a401780311966160453d827d24e20e1c1878061194100c60058a7b0b9a023402b8cb119421c24613402f805241349dc80730a6a1b7482c836b001629ec65985810cfe1d7447187e10f320ca4a3d9483184d00a6013800b005e00a4537803118d6017c644877300f2257c13f88df1836233c84e925518f9017e005802900620a54537802f0b1e0dfc02b8c1b00be31f495e812d03dd017e005827f0e621b042ab808d18ee50c493c8327057d015e8e6816502d60dfc2c7873906be1124040832107060272018c00b005229bc01793b9209a32242bb877300ca306c9e28c77089a01cc63e86dd2aa64952014c00b005e00c413e808500ae017c0508029089a3434665877300f100a613e836b0126002c1a88cd91a0234346298285027a00a2050c00b00be015c018827d005e02842c0877300f24b3c61940a1801600bc018808500ae09f41b5873f052a0c0c8c6821281271dcc03c807680db002c680943718a5017e005802f010a4274018805701aa462c005827d00be01e4a5c8d0c80bf002c02f8cd880af002c042802f06ee05b4826831507de14d429f857700ca024c22680730dba1bfc03680a10ee6343424d86c10aae02dc8b1841108b2015c08e83a119de130428583c5096102de18a816d2969028600580a11a1a177c62340a18016495446688db24be3032039d04d0a6a0c540b6837700e5024e032904d0a6a0ddc9ce832f08a901968268535291e0c540b68064810b002c018802f052a136439c808d277247342c7837f269a021c3bf815702ca4ef433c82f50b824d1c95e83d70dba02042a4854b010a33d43848c46810b002c13e836b0e62126c3608085045e50c419480d119850216005827d06d630cc61f88450afe11dc2118801064e1f3a03bc00b19862204619403180160dac0178031154e160400587731eca177c46f8a5f119e427401e403180160a5439c808d277247342c7837f0efe2a645438157277a4d1c1428307257a1b740408a9f05c2297c36080310ff501ce07e82fd00e60cbc8b181d480cb40d4a5a8382807b495454f402f804e002c017840d190d00be013800b005e09f401e840d1a2e0194628822f00ee15c418086dd0dce335c1bb816d062a03f417e816700e6032a03bc00b005e00f4206827d1a2e0194628949919fd019600585810e66035484e8cff1a16126c2aa947b287a108c42583270f8d0186005867f293250f42118c4718660c9c2aa846080bf0e54661403d801600bc13e836b052a1ce404693b90b9a163c1bf8cff269a1dfc33c864d08ee02041178c50805f)))) (q (q (ReplayFast.packedGroup 6 0x29a2007c0a10f16077c0078b3e80830324020820500a6096a006c02d0019036608a8b1901b2077c0f38b3f0b162a5208acceb01b241cc01486ac81eb057c0e2405d8e7e01741338044814f1cfc02e915b0089017613380390f0a03d402e8635014e00a417b845081eb09ac01c80f4820314fc2d340f58032080c79f40eb861a021206fd157255e020204cc1a320e62a040f381e1160e2e040d180d3150101a61de84270775015e3988423246649e200fc35b003e101c1f880570e7247341bf8071269a060c9c5810080af007c203834b085e015c0d28161034207ec2ad86550ee607cc90a4057803e0d2c0e181590616007c1f8842f080e4de40e1815900ae026403480fa8133007c1f8842f080e4de40e1815900ae026439f918c8133156c0fd921508ba195406f4057832e066421a819306960c2c0fd8655253d007e00f81e900ae044407a405786d20454185834b0e7e1dcc22e838d035e206c40e88db119e3d940f2817901d6015c0e7855b24e648540b1864f283e08d49df4057823e3cfa00fcf3f00ae079c0e2811f2596007c04c405780ae059e0f381c480e301c48e640579e7e08cc105917d042a079c0b48773041d01160c28245013a01140e293ff038a03bc02b827f041607aa02bc1c502ea05ac33581e102ce085c1e3876f0d7650ec02b4045848a027410193eb0f0a0c5c02290e482630784098424983c200ba057c0ef015d04de0f08136848b027411cc039003106160c2809d007208e479f40a78072029a11cc039030a029a057c239015e0572112c38b1fc9088e1928382843f0cec13741218242088c10f82251d7d049604281250181080e07781f580ee0822022c7850da2011432d8665082a07d4396412f8052080c22840b381de4a2c03b40af815e073c05a812e815f02cc0578136818f031c291424183be28d2063c0c700aa548a11fc8330b4d06e6185830d037108f61b6836b01d108e605880b3005d018607781e71e7e01840e24233a6f23cfa0e8c17b060e069209cc13903a108b653a8a8f24aa2a4a0acc15902cd014e02984ae844b088c1f28ed28447048410f83fb07c63b0210fc3ff07fa0f9a090c12129e610041f58fee843714dc561421183be024a0b2c3b1067d056621781c480a7014c175414f8312037c0f58199048e05820a2c1df03d504f60e8811383be059204bc0971d4e3a7a04bc09707ee0fac7c14063a93e018c7c984011f29018e1f583ed1f390186a10811e805f00bc556813d20e6044a017c13d005e46042968537075d00be0178b5f027a1624030876f0b4e15943b98b5c80c32d6409e8fe900c200bc1d388df119e099c5ae92550b762d5a030c13d0f1600bc5af813d169e0efc5ae877329da16244418b57028a01845ac85ab00c604f42d5802f16be12545148f65169a020c0f38aac80c7155c0178b5f0ee604f446f88cf280a018c24a8aad0227079c514406196a2155c0178b5f0ee60e9c03088e10f2e044c0318aac828b04f42c48883169e0efc7f484db029d00be017813d0f0604f413a858911060512017c02f0ede4d1c36e80e10cf204f499c8b5706fe16240ee815725a22d6493a85ab0ac611c45aa84230afe11ac16e884d16a61e5c9e9402f827a16241bf942125a22d643c0933901c216ac5ab90c9005e12445a94063827a1aec3608b4f062e018c2018b52829f2d7409e858916b22d5c556850d0f16126c8c083d116a62d541d1814f028a2d7c3b9815916a20c4c1bb82892a16077494782b4828b2d5c09e83d116aa46045a983a30f162d649d88145022247340c184950776106a0a7cb5d169e0d941b8814f0ee62d7a002c33d000a0b12107c1d702d24b840f5420b81aa3cfa104c1e1012508061a5921482731dcc09c40a5878e0d8c052907a8017002c1a441ff80160eda01cc00b0071071600581c483fb002ca6241fb801651d20f9c00b280d07b6005938883d7002c57241e980162a1a0f2c00b14dd07660058c1a83af002c57b41d58016321a0e8c00b1765073e0058a988377002c63541b98016323a0d2c00b1985068e0058cba8343002c66c419f80162c920ccc00b1899065e0058cfa8327002c68941898016309a0bdc00b194105d60058b0282e7002c658416b80162c3a0b4c00b1665059e0058abc82cb002c59841638016297a0b0c00b186505760058c3e82a7002c569414b8016301a0a1c00b17a105060058bc4827b002c5ad413980162ed209bc00b173d04c60058ba6825f002c51b412d80163032093c00b17f504560058a208213002c63b40fd8016320207dc00b1a0103d60058aa681d3002c64440df8016314a06cc00b19dd035e06c932481a7159c82c807681a31624972800281971cec39e8036816f002c0f08b6c80df002c149405f801607845da40598016016483980390efe01241064059a0e6023402f800d001641cc0378c0d20e61dcc05b80c1024e1b0492a88d311ae1fc43cd82d9116e02b402c848f021602440738453071e006a02cc00b20e6016466140c18016300205bd073012501be005907317bd017e005800d20e600e402f8cb11766345c00580391a22342c24d87330aba07042c0842d084603d440787c718a21e6446f80e7190e19fc7b283cf0ede04e4676405f8016156c3989073001a0164a62805f010a33645da8d131a1a0a140e0806e80bf002c3b980850126) (ReplayFast.packedGroup 6 0x38c3bf9347239a037407086830072163c39c80030046129a013c77f00320dfc2c7868b277a01840f0928b0125007e54e8a9b004229aa001c0270006010401c80e7003e0cbc1a1835b008e013c02b8045025a1dcc02d818f0099015e073803900f6015c3b7805b847a02bc096805b02a6027406080eb0425016e0ba815502e603ac0104057847a04b42c1918d015e015c182838d1036236c3ad867f0285015e0a980eb1f01013e07385af05a60136073803903fa0132023c0410006039c05781db01c6011c2f481ab025201d404880c3021600f403140478b1e007c1ad804706ea0c62023c01f06b601040ed81c501d6038c038800301ce02bc023804f04863c44081819b1d31011e1ad80eb0b1e0ccc3bf805b039a0494788401f8006010407380af008e138405c8123003e0112023c12d0082000c0738141008e0e2407f8142808f011c33a81c50072039c0728057028204d42a5853b047a02bc032804503aa4dfc138867f06263dfa032c0e70ee6080432a80ff0211015e075804d824e050404e8143231a0542023c67501ce02bc01c81ab025a050404e8143231a08bc20580648083000c00c81e70032015c0a940038006010400c80d503ce071408c8080808303541af94d5095e00e43d180c9049a047429a81c5080e03ac2469493008e0234042801b0182069c020918c808f4b6411b8017008e0154275810b0d3a00f40d680a8800706c406f80d5038a079c06a80df038a455c1af804d14860c2c84f80bf019e159c0e9800306fe29441138a3f00421e2452741b1a13e02fc067835f0ace074c001837f01aa037c0e2804d22ae028c5218a510716068c123928314824de452441a385f6292a0d0cf8f1f2e04c47d0419d833a05b40078fd2833b3b2c0988eba827304e47fd41999eee3de40988f7a80ef01dc7c9409b8ede1684292401d813613242de8199003a42a2010c34b0ee600820a4c2770e4605241ac809a833316fc1da842a813314d429b8098832f08c402c407580ea081a0cac195038a008c0884195832a05a42c485a3038906563c58168827705a415781c480ef3a7c09c8f8680a705b40988e9a8087014c0218137030a3e4a01ec49309220064243819503ce071403b813b00790656249849102cf082400c4073a68e1a643b6406b80d601ca051c02f02ce00bc07783d10416028a0c9cedd1dbe057c76540d381a63c0c77d81311de9034e0698ef3026e3be2069c15f030a3bba065c02908a1015e03b915d00ad02862b0849d219a02842a4402f81de09fc13e81e107160e140698093005e2ce42c48fe906f6020c15d8b3d03ba11445a5815703c6504c078821905062cec83b905d26d21a2406540d381de00a40698451010607b20c1c1591d7d04ce24781c482374ce402d41078caa156c083936d0179041e1a9929080cb01940a54101807204f40ef80e50abe075c0b481c51eca123c0f881b4817b02d432a843880b74734070934701ba016a059c4d71185022e461853709ae1ebc04540958b0a140493785370b4d023e29c810080a73e247ca81311f39010e7c3815f1f05002e0d981b10016014c2c481dd06f6010a029c58903ba0cd4048810708a6086c08d4043a302014a005c315001500f600c80b3007a00a482c915d08a214dc29a8057011e088a005c317001607d400c400b862e002c042830500720274021809300b20f548c6946b005a0302021c1b10366010c29b853d0266074a021c043028200e404e81b304a6049c32a855b012a0c5c04280bd018202ac1e988d5105e060c902400f87ee003a0c6c3f9001d06161fa800e830711cc007417d8a26003a0bdc50b001d05e61f6800e82db0fac007415f87d2003a09cc3e1001d04de1ef800e82630f74007412f8802003a068c14701a104860b68a5a823302e409740d381de034a03bc0ef00ed037627b8118800b0ccc00240c5877e057a04bc58108c1018e00780970e96018a05bc1b9024102be0ff8140814b1464007407f8de612b2037c585047d017e03f800e80af03bc02b80a5005206bc945808303dd015e12480ef014a01bc09b80dd015e02dc9e280ef014a020c0d7806f274a04dc3b7868b062e031402f8139286604c42c081c10d76126c02b40af81de029403781370caa4e9406e80af04f608bc44091790ede1aec18b943281bb08c418b80ef001e02bc06e950b026e04c424083a3092e3bc20b6c27f2a2505ae1c283891f4503d60db80f482c7066c0ce8ed682bf00e40524159878a003a090c16b060e05d208fc41f0242003a08ac2470bfa05ea079c1df038903b63b981df02d1036610881528153063400740a58e7e011414480a906ba1cdc052823b062605f40798f3e814b0ddc14480a900321cdc06c90f3254e0af405240d9815203649718f3e81b31cdc1ae937f06ee53940ca40a986ba1cdc06c831106ee4dfc0b680a929ca087c07640d98e7e0112055c3a3001d028605584a88133164c3954053a8864f5a007c0a10b1201743c583d11106003c0e28fe90a5a41cc0d480990a6e152c59f81c103c22a4c5478a8d0e62108c1d784510afe126c2f98229119a237c029822d12be0c5c06c80878a3a021a029c0a10f1616241e8800f038a06a459f81e120e62a342968537075e11442bf805d15261cc44418a8f0382126c29988030fca3fa404c877307120e2c06c828d0636)) (q (ReplayFast.packedGroup 6 0x160238075000e00e400280530e950016009801b000a01d4003869d0d420004065803901ae002c017801700e6059200dc00500ea001caa186a1001a068400583890331004e0028075000e550c350807c800f001400c801f000e1cac3968fc500f2006a003c01f000a017400c8317000e006c7e291990e4617242de804f0db5001e18a801f000a01d4000805d035e0064065803909ca009c00980070775004e391815b062e004c028805523ca05640258029025e3fe47a58f171ed61764019803e80533a3c01a8e7500523b1a025cf191e9a3bec7fe8029854e2f6c52080b11675009e0278290803f002c00c807500721cb400f804b23e5007e0028f490032009c014400582de00640238005037a00640238317008a0164024807100de06dc37e801e806b3a04741815f1cfd00760ef8a26802b1394022801d00c2005400990a9006a16f41dc84c300b5007600e874e8047008c033407d80fa0e2c0064023810205b401140819d3a057c750407d833a3f9409c8edc80ef079c00b40679f3a3a7c0bc8f92805301dc033400f80523e247ce800f1d4101ee0b18f211e3a04bc74240799ea206fa03bc0771f7e04c47d74077878604dc03b406780f23eda01bc03700ce022203ccfa9030a3ed203bcfad02be3ea203ac019006101ce1c58385256a3bb2002c08b0009001e003800480e30254002406f81660012034c0a100090196047800480c701bc002406180d2001202dc0c7000901660d4800480af0884002405383ee0012027d3390009013646180048093220c0024047a3020012022c585000901062b0800480771624002403989160012018c5ab000900b62d38004805300a47c3818d1d3d00a609781851d35009630b82ce804300142a0853b0b4e151c2a2803d0135006e20e80a880331e2c002400d80ee00340298f82801b01dc029800f1d3900160128003008e00640738239028600a4096918d005a01f4093867f1eca108c46f88cf000a02140068020800b001400d80470032011400180930abe070409f83230296025c060402d808e08e4001802500524634096801901ce050c07f81408053011c00c8001047204343bf80bb0419008e0978f948043030492a809c803f534c85440178032005c1338a9a802f007c228802314ee005c54e80190b121dcc01081c506e2147c54b4021802e2a743b9801f08a2008c53b836d0e6600642c48fe900522a0c5198307050a1b9c01880f100f2070446f88e102ae0b243fe81dd05be0dec1328a6a803f008c53b80190b124b645418307005a2a6c01081c525a205bc041801f065a0cdc19c9443291e028406f8a971eea28ca016c2690031008e00c82670032008c0e28fe91506005c54e8a9b0ee614b43c591810a6e15841d78a97035e05ec3738159204e3f147fd401f802e020c090801e8047005c54e801903be28cc1e5937915062a5c0628a9b0ee64a0c0d14021802e2a7400c81df0ee60a845198247152e159c525849d00420cb40e484248043159c0c380d12946232a00bc01903f228cc3c180f30032005c1bf92d1019628cc7f48a83153647340ab818b26721b7454b802114ee0c5c0434021860e0a14422929d06a9005e3be85650e72162408d40078292552a000c4950006024c00380010072123c00b8471004203343b9838b01f6039c21180e9045e041a010c48f0042071424a80030421008600184950045001e24a8006800312540008007800a0112000c007092a005c0108005005a0004006814f028a11ec04940018042125400b803d000e039c0028161005a0624142830703b20dac1a58731000200e48e6807106fe01cc08280e302ae045c36e824305c2024c1b287fb038251b41a0402d892a00f4247800726f2024c11880f28043039c0038495091e005c01e803b0042024c0ef81c5005a065a010c0050082069413c834b26f217a40e881c504560082020c00502a217ec05a809326f217a405b403b800a11c408481bb0846156c32a927311aa20bc21c80bd015a024c8f692bd26f211ec0a381c501fa0bac08a80e8800f12540028471007a005c2478495000e0112010c0fb021205740d2827906160082003c1410182001c093855724e6195407c402b83263b743a5819c804f0e241c2816b1f2e04dc7c740238046072c1ea8058802f039c24a8039091e11c4093814308460dac00b812d231a116a00bc049002d009600180d8802f123c0e28495024e108c073814308e2005c01194d50421005e096867f06e600e48c68f30800f03040558126800b4ecc0028507009a000c0498f3f014e04f400381df0ee604ea003c00301263cfc053813d0abe0d5c073800503be040409d81c503ae3d940128017094205dc24788df046e412c3da88cf0a7e04740e382ad263900160018093009e010401180ed0006024c0ef802701ce00140278041004605a40cf81d7043a05d2002c0410006024c0278023004e039c0728313000a05dc07681df032a07140eb8191091e00ec229931d0c9e0e62002c04f004e039c02b828900060ddca11921f000e0fbc8b88623281a004ca2b8005021e00ac38882ca8057047c015813280af0ddc0c0404f86ee4b44026c04f00060132027c171004d013602c802680830104023c0ef004d010600c8003014e024c96c811302e20162013c00302cd008e01181110046006401382028047) (q (ReplayFast.packedGroup 3 0x124003800b0b0e0024069804300ee03dc12080a501560892005c00d000e006401d8049007200f4011838b0055001e00c803b0092013400280010222008402b8039038a00f4005800f0022005406d86a302fe0984a5d90a90132132c97b82b1013e001c051807b20ba01b2008c021007600e401e8005000204ac3c7852104ae510c0348503029a03d2007c03d0021003601d8039007a1a84016806500821d2c009840900c6185434e803d00021a5c01d863b001e001404f94a1001a01aca6b4013807a00e400281c500021144aa1817d013e060a007c045007a009431d8635294200da005c5c909e601fa003c69d001d) (ReplayFast.packedGroup 2 0x3200c4000803d0072001c0018005038a017c00e4007800600f400381ad007a001401c8001000e1144006803b0012010400c802c801307140be8183038a05f42c3800901a6010c03b80f7048202ac0ac8fce800f003401d80050072071401e80010032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34807 : (runProg 6 (evenMask 217) (s34807,get4 s34807 0) p34807).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [12, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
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
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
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
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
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
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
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
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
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
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h32 h39 h71 h79 h80 h84 h88 h103 h108 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u96 := (R u32 Z1606 32)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s34807 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3578,Z7789,(R u1 Z3 1)⟩,⟨(R Z905 u20 20),Z4692,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1838,(R (R Z5398 u20 20) u84 84),Z1838,Z1838⟩,⟨(R u49 Z2576 49),Z6528,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z162 u20 20),Z3741,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1224 u20 20) u56 56),Z4839,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2043,Z5572,Z2043,Z2043⟩,⟨(R Z2809 u56 56),(R Z6757 u108 108),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u16 Z373 16),Z4010,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1411,Z4985,Z1411,Z1411⟩,⟨(R Z2237 u108 108),Z5810,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3035 124),Z7015,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4308 u20 20) u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u32 (R u16 Z1616 16) 32),Z5128,(R u32 (R u16 Z1616 16) 32),(R u32 (R u16 Z1616 16) 32)⟩,⟨(R u45 Z2394 45),Z6216,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u124 Z3296 124),(R Z7642 u88 88),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3618,(R Z7828 u108 108),(R u65 Z26 65)⟩,⟨(R Z960 u20 20),Z4746,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1870 u108 108),Z5434,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2615 113),(R Z6573 u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3799,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1321,Z4887,Z1321,Z1321⟩,⟨(R u109 Z2116 109),Z5620,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2883 120),(R Z6823 u88 88),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z471,Z4051,Z471,Z471⟩,⟨(R u29 Z1475 29),Z5028,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2266 u60 60),(R Z5926 u108 108),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3096 124),Z7279,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z580,Z4399,Z580,Z580⟩,⟨Z1712,Z5163,Z1712,Z1712⟩,⟨Z2475,Z6284,Z2475,Z2475⟩,⟨Z3352,(R (R Z7672 u88 88) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3674,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,(R (R Z4786 u20 20) u84 84),Z1095,Z1095⟩,⟨Z1957,Z5479,Z1957,Z1957⟩,⟨Z2705,Z6628,Z2705,Z2705⟩⟩,⟨⟨Z282,Z3855,Z282,Z282⟩,⟨Z1351,Z4920,Z1351,Z1351⟩,⟨Z2161,Z5674,Z2161,Z2161⟩,⟨Z2965,Z6850,Z2965,Z2965⟩⟩,⟨⟨Z500,Z4135,Z500,Z500⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5079 u20 20) u84 84),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2320 109),Z6008,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3169,Z7522,Z3169,Z3169⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4556,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1763,(R (R Z5320 u20 20) u84 84),Z1763,Z1763⟩,⟨(R u113 Z2508 113),(R Z6404 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3491,(R Z7714 u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3716,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1147 u88 88),Z4811,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u39 Z1983 39),Z5519,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2769,Z6683,Z2769,Z2769⟩⟩,⟨⟨Z299,Z3883,Z299,Z299⟩,⟨Z1383,Z4959,Z1383,Z1383⟩,⟨Z2198,Z5769,Z2198,Z2198⟩,⟨Z3012,Z6876,Z3012,Z3012⟩⟩,⟨⟨(R Z537 u15 15),(R (R Z4262 u20 20) u84 84),(R Z537 u15 15),(R Z537 u15 15)⟩,⟨(R u93 Z1535 93),Z5102,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2356 109),Z6080,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3254,(R Z7548 u108 108),Z3254,Z3254⟩⟩,⟨⟨(R u32 (R u16 Z791 16) 32),Z4619,(R u32 (R u16 Z791 16) 32),(R u32 (R u16 Z791 16) 32)⟩,⟨Z1822,(R (R Z5350 u20 20) u84 84),Z1822,Z1822⟩,⟨(R u49 Z2528 49),(R (R Z6468 u88 88) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3540,(R Z7751 u108 108),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3585,(R Z7797 u108 108),(R u1 Z8 1)⟩,⟨Z927,Z4708,Z927,Z927⟩,⟨Z1850,(R (R Z5407 u20 20) u84 84),Z1850,Z1850⟩,⟨(R u49 Z2587 49),Z6536,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z166 u20 20),Z3760,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u93 Z1281 93),Z4847,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2069,Z5580,Z2069,Z2069⟩,⟨(R u120 Z2820 120),Z6768,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z392,Z4016,Z392,Z392⟩,⟨Z1416,Z4993,Z1416,Z1416⟩,⟨Z2243,Z5842,Z2243,Z2243⟩,⟨Z3043,Z7030,Z3043,Z3043⟩⟩,⟨⟨Z567,Z4318,Z567,Z567⟩,⟨(R u32 (R u16 Z1625 16) 32),Z5133,(R u32 (R u16 Z1625 16) 32),(R u32 (R u16 Z1625 16) 32)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z6232,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨(R u120 Z3304 120),(R Z7646 u88 88),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3633,Z7835,(R u65 Z30 65)⟩,⟨(R Z986 u84 84),Z4753,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u109 Z1906 109),Z5441,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6584,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3811,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1328,Z4903,Z1328,Z1328⟩,⟨Z2136,Z5636,Z2136,Z2136⟩,⟨(R u120 (R Z2891 u88 88) 120),Z6838,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z480,Z4067,Z480,Z480⟩,⟨(R u29 Z1481 29),Z5041,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2300 45),Z5956,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7319,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u16 Z584 16),Z4419,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1733,Z5176,Z1733,Z1733⟩,⟨(R Z2485 u80 80),(R Z6356 u88 88),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3373,Z7688,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3680,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1114,(R (R Z4792 u20 20) u84 84),Z1114,Z1114⟩,⟨Z1963,Z5492,Z1963,Z1963⟩,⟨(R u113 Z2719 113),(R Z6644 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z287,Z3866,Z287,Z287⟩,⟨Z1356,(R (R Z4940 u20 20) u84 84),Z1356,Z1356⟩,⟨Z2180,Z5687,Z2180,Z2180⟩,⟨(R u124 Z2973 124),Z6854,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z504,Z4152,Z504,Z504⟩,⟨(R u32 (R u29 Z1503 29) 32),(R (R Z5086 u20 20) u84 84),(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6024,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3183,Z7531,Z3183,Z3183⟩⟩,⟨⟨Z714,Z4568,Z714,Z714⟩,⟨Z1799,(R (R Z5330 u20 20) u84 84),Z1799,Z1799⟩,⟨(R u113 Z2512 113),Z6420,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3500,Z7729,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3722,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1161,Z4816,Z1161,Z1161⟩,⟨(R u39 (R Z1999 u7 7) 39),Z5526,(R u39 (R Z1999 u7 7) 39),(R u39 (R Z1999 u7 7) 39)⟩,⟨(R u120 Z2773 120),Z6696,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u79 (R u71 Z340 71) 79),(R (R Z3910 u20 20) u84 84),(R u79 (R u71 Z340 71) 79),(R u79 (R u71 Z340 71) 79)⟩,⟨Z1391,Z4965,Z1391,Z1391⟩,⟨Z2210,Z5777,Z2210,Z2210⟩,⟨(R Z3020 u60 60),Z6951,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z542,(R (R Z4275 u20 20) u84 84),Z542,Z542⟩,⟨(R u32 (R u29 Z1554 29) 32),Z5108,(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,⟨(R u109 Z2360 109),Z6096,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3260,(R Z7590 u108 108),Z3260,Z3260⟩⟩,⟨⟨(R u16 Z795 16),Z4655,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1826,(R (R Z5357 u20 20) u84 84),Z1826,Z1826⟩,⟨(R u49 Z2532 49),(R Z6484 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3546,Z7761,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3593,(R Z7801 u108 108),(R u1 Z18 1)⟩,⟨(R Z931 u84 84),(R (R Z4735 u20 20) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1857,Z5418,Z1857,Z1857⟩,⟨(R u49 Z2591 49),Z6548,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z178,Z3764,Z178,Z178⟩,⟨(R u93 Z1293 93),Z4863,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u120 Z2073 120),Z5597,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2868 120),Z6798,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4028,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1442,Z5000,Z1442,Z1442⟩,⟨Z2249,Z5855,Z2249,Z2249⟩,⟨(R u124 Z3080 124),(R Z7227 u88 88),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u16 Z571 16),Z4336,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5150,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2435,Z6252,Z2435,Z2435⟩,⟨Z3320,(R Z7652 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3641,Z7848,(R u1 Z36 1)⟩,⟨(R u29 Z1051 29),Z4758,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1937,Z5448,Z1937,Z1937⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6597,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z262,Z3817,Z262,Z262⟩,⟨Z1337,Z4908,Z1337,Z1337⟩,⟨Z2150,Z5645,Z2150,Z2150⟩,⟨(R u113 Z2921 113),Z6842,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z488,Z4087,Z488,Z488⟩,⟨(R u93 Z1486 93),Z5049,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2310 45),Z5980,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7390,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z599,Z4451,Z599,Z599⟩,⟨Z1749,Z5182,Z1749,Z1749⟩,⟨(R u49 Z2492 49),Z6372,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3430,Z7696,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3688,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1127,(R (R Z4798 u20 20) u84 84),Z1127,Z1127⟩,⟨Z1971,Z5501,Z1971,Z1971⟩,⟨Z2742,Z6656,Z2742,Z2742⟩⟩,⟨⟨Z291,Z3875,Z291,Z291⟩,⟨Z1360,(R (R Z4946 u20 20) u84 84),Z1360,Z1360⟩,⟨(R Z2185 u108 108),Z5693,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z2985 124),Z6862,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z509,Z4171,Z509,Z509⟩,⟨(R u29 Z1507 29),Z5090,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2332 45),Z6048,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3208,(R Z7539 u108 108),Z3208,Z3208⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4588,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R Z1813 u103 103),(R (R Z5335 u20 20) u84 84),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2520 113),Z6436,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3527,Z7735,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3727,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1190 71),Z4824,(R u71 Z1190 71),(R u71 Z1190 71)⟩,⟨Z2030,Z5546,Z2030,Z2030⟩,⟨Z2777,Z6708,Z2777,Z2777⟩⟩,⟨⟨(R u16 Z364 16),Z3980,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1400,Z4970,Z1400,Z1400⟩,⟨Z2215,Z5788,Z2215,Z2215⟩,⟨(R u124 Z3026 124),Z6993,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z546,(R (R Z4285 u20 20) u84 84),Z546,Z546⟩,⟨(R u29 Z1566 29),Z5114,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2364 109),Z6184,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3267,Z7611,Z3267,Z3267⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4671,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1830,(R (R Z5376 u20 20) u84 84),Z1830,Z1830⟩,⟨(R u113 Z2553 113),Z6496,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3566,Z7775,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,Z7816,(R u65 Z22 65)⟩,⟨Z936,Z4739,Z936,Z936⟩,⟨(R Z1866 u108 108),Z5425,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2605 113),Z6564,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z189,Z3793,Z189,Z189⟩,⟨Z1310,Z4871,Z1310,Z1310⟩,⟨Z2083,Z5615,Z2083,Z2083⟩,⟨(R u120 Z2874 120),(R Z6818 u88 88),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4044,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1460 u84 84) u96 96),Z5020,(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,⟨Z2257,Z5874,Z2257,Z2257⟩,⟨(R u124 Z3087 124),Z7259,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z575,Z4362,Z575,Z575⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5156,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u16 Z2454 16),(R Z6268 u108 108),(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3335,(R (R Z7660 u88 88) u108 108),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3649,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1077 93),Z4766,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1948,Z5464,Z1948,Z1948⟩,⟨(R u124 Z2662 124),Z6612,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z275,Z3843,Z275,Z275⟩,⟨Z1347,Z4914,Z1347,Z1347⟩,⟨Z2156,Z5666,Z2156,Z2156⟩,⟨Z2942,Z6846,Z2942,Z2942⟩⟩,⟨⟨Z496,Z4115,Z496,Z496⟩,⟨(R u93 Z1492 93),(R (R Z5074 u20 20) u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2315 109),Z5996,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7505 u88 88) u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4488,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1759,(R (R Z5313 u20 20) u84 84),Z1759,Z1759⟩,⟨(R u49 Z2499 49),Z6388,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3456,Z7704,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z87,Z3710,Z87,Z87⟩,⟨(R Z1143 u88 88),Z4803,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1975,Z5512,Z1975,Z1975⟩,⟨(R Z2757 u56 56),Z6672,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z295,Z3879,Z295,Z295⟩,⟨Z1375,Z4952,Z1375,Z1375⟩,⟨Z2189,Z5701,Z2189,Z2189⟩,⟨Z2991,(R Z6866 u108 108),Z2991,Z2991⟩⟩,⟨⟨Z522,(R (R Z4256 u20 20) u84 84),Z522,Z522⟩,⟨(R u93 Z1531 93),Z5096,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2336 45),Z6064,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3234,Z7543,Z3234,Z3234⟩⟩,⟨⟨(R u79 (R u71 Z767 71) 79),Z4600,(R u79 (R u71 Z767 71) 79),(R u79 (R u71 Z767 71) 79)⟩,⟨Z1818,(R (R Z5342 u20 20) u84 84),Z1818,Z1818⟩,⟨(R u49 Z2524 49),(R Z6452 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3534,Z7747,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3735,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u32 Z1203 32),Z4831,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u39 Z2035 39),Z5557,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2787,Z6730,Z2787,Z2787⟩⟩,⟨⟨Z369,Z3995,Z369,Z369⟩,⟨Z1407,Z4977,Z1407,Z1407⟩,⟨Z2232,Z5801,Z2232,Z2232⟩,⟨(R u124 Z3031 124),(R Z7002 u108 108),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4292 u20 20) u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 Z1592 93),Z5121,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2383 45),Z6200,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 Z3291 124),(R Z7634 u88 88),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4676,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1834,(R (R Z5383 u20 20) u84 84),Z1834,Z1834⟩,⟨(R u113 Z2557 113),Z6512,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3572,(R Z7779 u108 108),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,Z7790,(R u1 Z5 1)⟩,⟨(R Z906 u20 20),Z4703,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1845,(R (R Z5401 u20 20) u84 84),Z1845,Z1845⟩,⟨(R u49 Z2577 49),Z6532,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z163,Z3756,Z163,Z163⟩,⟨Z1254,Z4840,Z1254,Z1254⟩,⟨Z2045,Z5575,Z2045,Z2045⟩,⟨(R u120 Z2815 120),Z6758,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u71 Z380 71),Z4011,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨Z1412,Z4986,Z1412,Z1412⟩,⟨(R Z2238 u108 108),Z5816,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3037,(R Z7016 u108 108),Z3037,Z3037⟩⟩,⟨⟨Z562,(R (R Z4310 u20 20) u84 84),Z562,Z562⟩,⟨(R u32 (R u16 Z1620 16) 32),Z5129,(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6220,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨(R u120 Z3298 120),(R Z7643 u88 88),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3619,(R Z7829 u108 108),(R u65 Z27 65)⟩,⟨Z979,Z4749,Z979,Z979⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5436,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2616 113),(R Z6575 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3800,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1322,Z4888,Z1322,Z1322⟩,⟨(R u109 Z2121 109),Z5623,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z6828 u88 88),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z472,Z4052,Z472,Z472⟩,⟨(R u29 Z1477 29),Z5036,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2267 u60 60),Z5938,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7285,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z581,Z4400,Z581,Z581⟩,⟨Z1723,Z5164,Z1723,Z1723⟩,⟨(R Z2482 u108 108),Z6289,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3355,(R Z7677 u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3675,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1107,(R (R Z4787 u20 20) u84 84),Z1107,Z1107⟩,⟨Z1960,Z5480,Z1960,Z1960⟩,⟨(R u113 Z2708 113),(R Z6632 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z284,Z3856,Z284,Z284⟩,⟨Z1353,(R (R Z4937 u20 20) u84 84),Z1353,Z1353⟩,⟨Z2170,Z5675,Z2170,Z2170⟩,⟨(R Z2967 u60 60),Z6851,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z501,Z4138,Z501,Z501⟩,⟨Z1500,(R (R Z5081 u20 20) u84 84),Z1500,Z1500⟩,⟨(R u109 Z2322 109),Z6012,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3180,Z7523,Z3180,Z3180⟩⟩,⟨⟨Z671,Z4562,Z671,Z671⟩,⟨Z1765,(R (R Z5321 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u113 Z2509 113),Z6408,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3495,(R Z7717 u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3718,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1148,Z4812,Z1148,Z1148⟩,⟨(R u39 Z1989 39),Z5520,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2770,Z6684,Z2770,Z2770⟩⟩,⟨⟨(R u79 (R u71 Z328 71) 79),Z3884,(R u79 (R u71 Z328 71) 79),(R u79 (R u71 Z328 71) 79)⟩,⟨Z1384,Z4960,Z1384,Z1384⟩,⟨Z2199,Z5772,Z2199,Z2199⟩,⟨Z3015,Z6877,Z3015,Z3015⟩⟩,⟨⟨(R Z538 u15 15),(R (R Z4266 u20 20) u84 84),(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R u93 Z1536 93),Z5103,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2357 109),Z6084,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3255,(R Z7551 u108 108),Z3255,Z3255⟩⟩,⟨⟨(R u16 Z792 16),Z4620,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1823,(R (R Z5351 u20 20) u84 84),Z1823,Z1823⟩,⟨(R u49 Z2529 49),(R Z6472 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3542,(R Z7752 u108 108),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3586,(R Z7798 u108 108),(R u1 Z9 1)⟩,⟨Z928,Z4731,Z928,Z928⟩,⟨Z1851,(R (R Z5410 u20 20) u84 84),Z1851,Z1851⟩,⟨(R u49 Z2588 49),Z6540,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z167 u20 20),Z3761,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u93 Z1286 93),Z4848,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u120 Z2070 120),Z5586,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2822 120),(R Z6772 u108 108),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4023,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u32 Z1419 32),Z4995,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2244,Z5845,Z2244,Z2244⟩,⟨Z3044,Z7177,Z3044,Z3044⟩⟩,⟨⟨Z568,Z4319,Z568,Z568⟩,⟨(R u32 (R u16 Z1626 16) 32),Z5136,(R u32 (R u16 Z1626 16) 32),(R u32 (R u16 Z1626 16) 32)⟩,⟨(R u109 Z2420 109),Z6240,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u124 (R u120 Z3307 120) 124),(R Z7648 u88 88),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,Z7844,(R u65 Z32 65)⟩,⟨Z988,Z4754,Z988,Z988⟩,⟨(R Z1920 u103 103),Z5442,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6588,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3813,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1329,(R (R Z4905 u20 20) u84 84),Z1329,Z1329⟩,⟨Z2145,Z5637,Z2145,Z2145⟩,⟨(R u120 (R Z2892 u88 88) 120),Z6839,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z481,Z4071,Z481,Z481⟩,⟨(R u29 Z1483 29),Z5042,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2301 45),Z5964,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7352,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z585,Z4429,Z585,Z585⟩,⟨Z1735,Z5177,Z1735,Z1735⟩,⟨(R (R Z2486 u80 80) u108 108),Z6360,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3413,Z7689,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3682,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1116,(R (R Z4793 u20 20) u84 84),Z1116,Z1116⟩,⟨Z1967,Z5493,Z1967,Z1967⟩,⟨(R u113 Z2720 113),(R Z6645 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z288,Z3868,Z288,Z288⟩,⟨Z1357,(R (R Z4942 u20 20) u84 84),Z1357,Z1357⟩,⟨Z2182,Z5688,Z2182,Z2182⟩,⟨(R u124 Z2976 124),Z6855,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z506,Z4155,Z506,Z506⟩,⟨(R u32 (R u29 Z1504 29) 32),(R (R Z5087 u20 20) u84 84),(R u32 (R u29 Z1504 29) 32),(R u32 (R u29 Z1504 29) 32)⟩,⟨Z2329,Z6028,Z2329,Z2329⟩,⟨Z3205,(R Z7532 u108 108),Z3205,Z3205⟩⟩,⟨⟨Z715,Z4571,Z715,Z715⟩,⟨Z1800,(R (R Z5331 u20 20) u84 84),Z1800,Z1800⟩,⟨(R u113 Z2513 113),(R Z6424 u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3503,Z7731,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3724,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1172 u7 7),Z4817,(R Z1172 u7 7),(R Z1172 u7 7)⟩,⟨(R u39 (R Z2001 u7 7) 39),Z5527,(R u39 (R Z2001 u7 7) 39),(R u39 (R Z2001 u7 7) 39)⟩,⟨(R u120 Z2774 120),Z6700,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u79 (R u71 Z343 71) 79),Z3975,(R u79 (R u71 Z343 71) 79),(R u79 (R u71 Z343 71) 79)⟩,⟨Z1394,Z4966,Z1394,Z1394⟩,⟨Z2211,Z5778,Z2211,Z2211⟩,⟨(R Z3022 u60 60),(R (R Z6975 u88 88) u108 108),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4276 u20 20) u84 84),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u32 (R u29 Z1555 29) 32),Z5109,(R u32 (R u29 Z1555 29) 32),(R u32 (R u29 Z1555 29) 32)⟩,⟨(R u109 Z2361 109),Z6100,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3261,(R Z7598 u108 108),Z3261,Z3261⟩⟩,⟨⟨(R u32 (R u16 Z796 16) 32),Z4656,(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,⟨Z1827,(R (R Z5358 u20 20) u84 84),Z1827,Z1827⟩,⟨(R u113 Z2549 113),(R Z6488 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3547,Z7762,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3594,(R Z7802 u108 108),(R u65 Z19 65)⟩,⟨(R Z932 u84 84),Z4736,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1860,Z5419,Z1860,Z1860⟩,⟨(R u113 Z2602 113),Z6552,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z180,Z3765,Z180,Z180⟩,⟨Z1304,Z4866,Z1304,Z1304⟩,⟨(R u120 Z2075 120),Z5610,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u120 Z2869 120),(R Z6799 u108 108),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4031,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u124 Z1443 124),Z5001,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2251,Z5856,Z2251,Z2251⟩,⟨(R u124 Z3082 124),Z7247,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u16 Z572 16),Z4343,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5151,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u16 Z2442 16),Z6256,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3324,(R (R Z7653 u88 88) u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3642,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1057 29),Z4759,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1943,Z5449,Z1943,Z1943⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6600,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z263,Z3818,Z263,Z263⟩,⟨Z1341,Z4909,Z1341,Z1341⟩,⟨Z2151,Z5646,Z2151,Z2151⟩,⟨(R u113 Z2927 113),Z6843,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z489,Z4095,Z489,Z489⟩,⟨(R u93 Z1488 93),Z5050,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2312 45),(R Z5984 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7396,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z605,Z4467,Z605,Z605⟩,⟨Z1753,Z5185,Z1753,Z1753⟩,⟨(R u49 Z2493 49),(R Z6376 u108 108),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3451,Z7697,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3691,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1131,Z4799,Z1131,Z1131⟩,⟨Z1972,Z5502,Z1972,Z1972⟩,⟨Z2743,Z6660,Z2743,Z2743⟩⟩,⟨⟨Z292,Z3876,Z292,Z292⟩,⟨Z1368,(R (R Z4947 u20 20) u84 84),Z1368,Z1368⟩,⟨(R Z2186 u108 108),Z5696,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z2986 124),(R Z6863 u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z510,Z4183,Z510,Z510⟩,⟨(R u29 Z1508 29),Z5092,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2333 45),Z6052,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3209,Z7540,Z3209,Z3209⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4595,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R Z1814 u103 103),(R (R Z5338 u20 20) u84 84),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2521 113),Z6440,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3528,Z7740,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3729,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1193 71),Z4825,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u39 Z2031 39),Z5549,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2778,Z6712,Z2778,Z2778⟩⟩,⟨⟨Z365,(R (R Z3986 u20 20) u84 84),Z365,Z365⟩,⟨Z1402,Z4972,Z1402,Z1402⟩,⟨Z2229,Z5796,Z2229,Z2229⟩,⟨(R u124 Z3028 124),(R Z6994 u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z547,(R (R Z4286 u20 20) u84 84),Z547,Z547⟩,⟨(R u29 Z1568 29),Z5117,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2365 109),(R Z6188 u88 88),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u32 Z3268 32),(R Z7617 u108 108),(R u32 Z3268 32),(R u32 Z3268 32)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4672,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1831,(R (R Z5377 u20 20) u84 84),Z1831,Z1831⟩,⟨(R u113 Z2554 113),Z6500,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3568,(R Z7776 u108 108),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3614,(R Z7818 u108 108),(R u65 Z23 65)⟩,⟨Z954,Z4741,Z954,Z954⟩,⟨Z1867,Z5426,Z1867,Z1867⟩,⟨(R u113 Z2612 113),Z6565,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3794,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1311,Z4874,Z1311,Z1311⟩,⟨(R u45 Z2084 45),Z5616,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2877 120),(R Z6819 u88 88),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R Z455 u77 77),Z4046,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1471 29),Z5022,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2260,Z5890,Z2260,Z2260⟩,⟨(R u124 Z3089 124),Z7271,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u16 Z576 16),Z4367,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5158,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u16 Z2455 16),Z6272,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3337,(R Z7666 u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3651,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1082 93),Z4767,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1949,Z5471,Z1949,Z1949⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6616,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z276,Z3847,Z276,Z276⟩,⟨Z1348,Z4915,Z1348,Z1348⟩,⟨Z2157,Z5667,Z2157,Z2157⟩,⟨Z2946,Z6847,Z2946,Z2946⟩⟩,⟨⟨Z497,Z4119,Z497,Z497⟩,⟨(R u93 Z1493 93),(R (R Z5075 u20 20) u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2316 109),Z6000,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7511 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z615 u108 108),Z4495,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1760,(R (R Z5314 u20 20) u84 84),Z1760,Z1760⟩,⟨(R u49 Z2505 49),Z6392,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3458,(R Z7705 u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z88,Z3712,Z88,Z88⟩,⟨(R Z1144 u88 88),Z4804,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1976,Z5514,Z1976,Z1976⟩,⟨(R u120 Z2762 120),Z6676,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z296,Z3880,Z296,Z296⟩,⟨Z1378,Z4953,Z1378,Z1378⟩,⟨Z2191,Z5707,Z2191,Z2191⟩,⟨Z2997,(R Z6867 u108 108),Z2997,Z2997⟩⟩,⟨⟨(R Z533 u15 15),(R (R Z4258 u20 20) u84 84),(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u93 Z1532 93),Z5097,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2337 45),Z6068,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3235,Z7544,Z3235,Z3235⟩⟩,⟨⟨(R u79 (R u71 Z768 71) 79),Z4603,(R u79 (R u71 Z768 71) 79),(R u79 (R u71 Z768 71) 79)⟩,⟨Z1819,(R (R Z5343 u20 20) u84 84),Z1819,Z1819⟩,⟨(R u49 Z2525 49),(R Z6456 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3536,(R Z7748 u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3737,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1204,Z4833,Z1204,Z1204⟩,⟨(R u39 Z2037 39),Z5566,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u39 Z2801 39),Z6748,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u16 Z370 16),Z3999,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1408,Z4978,Z1408,Z1408⟩,⟨Z2233,Z5802,Z2233,Z2233⟩,⟨(R u124 Z3032 124),Z7003,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z554,(R (R Z4294 u20 20) u84 84),Z554,Z554⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5122,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6204,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨(R u120 Z3292 120),(R (R Z7636 u88 88) u108 108),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4687,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1835,(R (R Z5385 u20 20) u84 84),Z1835,Z1835⟩,⟨(R u113 Z2558 113),Z6516,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3574,(R Z7781 u108 108),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3581,Z7793,(R u1 Z6 1)⟩,⟨(R Z907 u20 20),Z4704,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1847,(R (R Z5402 u20 20) u84 84),Z1847,Z1847⟩,⟨(R u49 Z2578 49),Z6533,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3758,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u29 Z1255 29),Z4842,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2056 u56 56),Z5576,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u120 Z2817 120),Z6760,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u71 Z383 71),Z4012,(R u71 Z383 71),(R u71 Z383 71)⟩,⟨Z1413,Z4990,Z1413,Z1413⟩,⟨(R Z2239 u108 108),Z5838,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3038,(R Z7021 u108 108),Z3038,Z3038⟩⟩,⟨⟨Z565,(R (R Z4312 u20 20) u84 84),Z565,Z565⟩,⟨(R u32 (R u16 Z1623 16) 32),Z5131,(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨(R u109 Z2409 109),Z6224,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u124 (R u120 Z3301 120) 124),(R Z7644 u88 88),(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3620,(R Z7831 u108 108),(R u65 Z28 65)⟩,⟨(R Z983 u84 84),Z4750,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5437,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2617 113),(R Z6576 u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3806,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1323,Z4896,Z1323,Z1323⟩,⟨(R u109 Z2122 109),Z5624,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6829,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z475,(R (R Z4058 u20 20) u84 84),Z475,Z475⟩,⟨(R u29 Z1478 29),Z5037,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R Z2268 u60 60),Z5942,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3100 124),Z7291,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u16 Z582 16),Z4403,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1729,Z5172,Z1729,Z1729⟩,⟨(R (R Z2483 u80 80) u108 108),Z6292,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3357,(R Z7680 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3677,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1108,(R (R Z4789 u20 20) u84 84),Z1108,Z1108⟩,⟨Z1961,Z5488,Z1961,Z1961⟩,⟨(R u113 Z2713 113),(R Z6636 u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z285,Z3857,Z285,Z285⟩,⟨Z1354,(R (R Z4938 u20 20) u84 84),Z1354,Z1354⟩,⟨Z2171,Z5678,Z2171,Z2171⟩,⟨(R Z2968 u60 60),Z6852,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z502,Z4143,Z502,Z502⟩,⟨(R u32 (R u29 Z1501 29) 32),(R (R Z5082 u20 20) u84 84),(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,⟨(R u109 Z2323 109),Z6016,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3181,(R Z7524 u108 108),Z3181,Z3181⟩⟩,⟨⟨(R u16 Z682 16),Z4563,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u39 Z1770 39),(R (R Z5322 u20 20) u84 84),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2510 113),Z6412,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3496,Z7725,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3719,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1149,Z4813,Z1149,Z1149⟩,⟨(R u39 Z1994 39),Z5522,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u120 Z2771 120),Z6688,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u79 (R u71 Z331 71) 79),Z3885,(R u79 (R u71 Z331 71) 79),(R u79 (R u71 Z331 71) 79)⟩,⟨Z1385,Z4961,Z1385,Z1385⟩,⟨Z2206,Z5773,Z2206,Z2206⟩,⟨Z3017,Z6880,Z3017,Z3017⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4273 u20 20) u84 84),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1552 u96 96),Z5105,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u109 Z2358 109),Z6088,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3258,Z7559,Z3258,Z3258⟩⟩,⟨⟨(R u32 (R u16 Z793 16) 32),Z4651,(R u32 (R u16 Z793 16) 32),(R u32 (R u16 Z793 16) 32)⟩,⟨Z1824,(R (R Z5353 u20 20) u84 84),Z1824,Z1824⟩,⟨(R u49 Z2530 49),(R Z6476 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3543,(R Z7753 u108 108),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3589,(R Z7799 u108 108),(R u1 Z11 1)⟩,⟨Z929,Z4732,Z929,Z929⟩,⟨Z1854,(R (R Z5411 u20 20) u84 84),Z1854,Z1854⟩,⟨(R u49 Z2589 49),(R Z6541 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z172,Z3762,Z172,Z172⟩,⟨(R u93 Z1287 93),Z4859,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2071,Z5588,Z2071,Z2071⟩,⟨(R Z2839 u103 103),Z6778,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z406,Z4024,Z406,Z406⟩,⟨(R u32 Z1425 32),Z4996,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2246,Z5846,Z2246,Z2246⟩,⟨Z3051,(R Z7181 u108 108),Z3051,Z3051⟩⟩,⟨⟨Z569,Z4334,Z569,Z569⟩,⟨(R u32 Z1628 32),Z5137,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6244,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3318,(R Z7649 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3637,Z7846,(R u65 Z34 65)⟩,⟨Z1042,Z4755,Z1042,Z1042⟩,⟨Z1924,Z5445,Z1924,Z1924⟩,⟨(R (R Z2651 u20 20) u56 56),Z6592,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z247,Z3814,Z247,Z247⟩,⟨Z1330,Z4906,Z1330,Z1330⟩,⟨Z2146,Z5638,Z2146,Z2146⟩,⟨Z2893,Z6840,Z2893,Z2893⟩⟩,⟨⟨Z483,Z4075,Z483,Z483⟩,⟨(R u93 Z1484 93),Z5045,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2306 45),Z5968,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7376,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z593,Z4435,Z593,Z593⟩,⟨Z1736,Z5178,Z1736,Z1736⟩,⟨(R (R Z2487 u80 80) u108 108),Z6364,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3422,(R Z7690 u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3683,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1117,(R (R Z4794 u20 20) u84 84),Z1117,Z1117⟩,⟨Z1968,Z5494,Z1968,Z1968⟩,⟨Z2731,(R Z6648 u108 108),Z2731,Z2731⟩⟩,⟨⟨Z289,Z3873,Z289,Z289⟩,⟨Z1358,(R (R Z4943 u20 20) u84 84),Z1358,Z1358⟩,⟨(R Z2183 u108 108),Z5691,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z2983 124),(R Z6856 u108 108),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z507,Z4163,Z507,Z507⟩,⟨(R u29 Z1505 29),Z5088,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2330 45),Z6036,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3206,Z7533,Z3206,Z3206⟩⟩,⟨⟨Z716,Z4583,Z716,Z716⟩,⟨Z1811,(R (R Z5333 u20 20) u84 84),Z1811,Z1811⟩,⟨(R u113 Z2514 113),Z6428,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3505,Z7733,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3725,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1174 u7 7),Z4819,(R Z1174 u7 7),(R Z1174 u7 7)⟩,⟨(R u39 (R Z2002 u7 7) 39),Z5530,(R u39 (R Z2002 u7 7) 39),(R u39 (R Z2002 u7 7) 39)⟩,⟨(R u120 Z2775 120),Z6704,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R (R u71 Z349 71) u103 103),Z3976,(R (R u71 Z349 71) u103 103),(R (R u71 Z349 71) u103 103)⟩,⟨Z1395,Z4967,Z1395,Z1395⟩,⟨Z2212,Z5781,Z2212,Z2212⟩,⟨(R Z3023 u60 60),Z6991,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4278 u20 20) u84 84),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u32 (R u29 Z1557 29) 32),Z5110,(R u32 (R u29 Z1557 29) 32),(R u32 (R u29 Z1557 29) 32)⟩,⟨(R u109 Z2362 109),Z6172,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3263,Z7604,Z3263,Z3263⟩⟩,⟨⟨(R u32 (R u16 Z797 16) 32),Z4667,(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,⟨Z1828,(R (R Z5373 u20 20) u84 84),Z1828,Z1828⟩,⟨(R u113 Z2551 113),(R Z6491 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3563,(R Z7769 u108 108),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,Z7810,(R u65 Z20 65)⟩,⟨(R Z933 u84 84),Z4737,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1863,Z5422,Z1863,Z1863⟩,⟨(R u113 Z2603 113),Z6556,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z185,Z3767,Z185,Z185⟩,⟨Z1307,Z4867,Z1307,Z1307⟩,⟨(R u120 Z2076 120),Z5611,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 Z2871 120),Z6805,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4042,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u124 Z1449 124),Z5012,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2253,Z5862,Z2253,Z2253⟩,⟨(R u124 Z3083 124),(R Z7250 u108 108),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z573,Z4347,Z573,Z573⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5152,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u16 Z2445 16),Z6260,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3328,(R Z7654 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3644,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1070 93),Z4761,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1945,Z5452,Z1945,Z1945⟩,⟨(R u124 (R u120 Z2659 120) 124),(R Z6604 u108 108),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z267,Z3823,Z267,Z267⟩,⟨Z1342,Z4911,Z1342,Z1342⟩,⟨Z2152,Z5652,Z2152,Z2152⟩,⟨(R u113 Z2933 113),Z6844,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z491,Z4099,Z491,Z491⟩,⟨(R u93 Z1489 93),Z5056,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2313 109),Z5988,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7493,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z612 u80 80),Z4476,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1755,Z5186,Z1755,Z1755⟩,⟨(R u49 Z2494 49),Z6380,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3452,(R Z7698 u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3707,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1140,Z4800,Z1140,Z1140⟩,⟨Z1973,Z5508,Z1973,Z1973⟩,⟨Z2754,Z6664,Z2754,Z2754⟩⟩,⟨⟨Z293,Z3877,Z293,Z293⟩,⟨Z1369,(R (R Z4950 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2187,Z5697,Z2187,Z2187⟩,⟨(R u124 Z2987 124),(R Z6864 u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z511,Z4187,Z511,Z511⟩,⟨(R u29 Z1509 29),Z5093,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2334 45),(R Z6056 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3216,Z7541,Z3216,Z3216⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4596,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨Z1815,(R (R Z5339 u20 20) u84 84),Z1815,Z1815⟩,⟨Z2522,Z6444,Z2522,Z2522⟩,⟨Z3531,(R Z7741 u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3732,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1194 71),Z4828,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u39 Z2032 39),Z5553,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2780,Z6722,Z2780,Z2780⟩⟩,⟨⟨Z366,Z3991,Z366,Z366⟩,⟨Z1403,Z4973,Z1403,Z1403⟩,⟨Z2230,Z5797,Z2230,Z2230⟩,⟨(R u124 Z3029 124),Z6995,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z548,(R (R Z4288 u20 20) u84 84),Z548,Z548⟩,⟨(R u93 Z1590 93),Z5118,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2381,Z6192,Z2381,Z2381⟩,⟨(R u32 Z3274 32),Z7625,(R u32 Z3274 32),(R u32 Z3274 32)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4674,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1832,(R (R Z5380 u20 20) u84 84),Z1832,Z1832⟩,⟨(R u113 Z2555 113),Z6504,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3569,(R Z7777 u108 108),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3615,(R Z7825 u108 108),(R u65 Z24 65)⟩,⟨(R Z958 u20 20),Z4742,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1868 u108 108),Z5430,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2613 113),Z6568,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3795,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1315,Z4875,Z1315,Z1315⟩,⟨(R u109 Z2110 109),Z5618,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2878 120),(R Z6820 u88 88),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z459,Z4047,Z459,Z459⟩,⟨(R u29 Z1472 29),Z5023,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2263 u60 60),Z5898,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u124 Z3091 124),(R Z7274 u108 108),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u16 Z578 16),Z4387,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5159,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2456,Z6276,Z2456,Z2456⟩,⟨Z3339,(R (R Z7667 u88 88) u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3671,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1083 93),(R (R Z4784 u20 20) u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1951,Z5474,Z1951,Z1951⟩,⟨(R u124 (R u120 Z2671 120) 124),Z6620,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z277,Z3850,Z277,Z277⟩,⟨Z1349,Z4916,Z1349,Z1349⟩,⟨Z2158,Z5671,Z2158,Z2158⟩,⟨Z2953,Z6848,Z2953,Z2953⟩⟩,⟨⟨Z498,(R (R Z4126 u20 20) u84 84),Z498,Z498⟩,⟨(R u93 Z1495 93),(R (R Z5076 u20 20) u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2318 109),(R Z6001 u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7514,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4511,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1761,(R (R Z5317 u20 20) u84 84),Z1761,Z1761⟩,⟨(R u113 Z2506 113),Z6396,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3488,Z7711,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3713,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1145 u88 88),Z4806,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u39 Z1978 39),Z5515,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u120 Z2763 120),Z6680,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z297,Z3881,Z297,Z297⟩,⟨Z1380,Z4956,Z1380,Z1380⟩,⟨Z2194,Z5759,Z2194,Z2194⟩,⟨Z2999,(R Z6868 u108 108),Z2999,Z2999⟩⟩,⟨⟨(R Z534 u15 15),(R (R Z4259 u20 20) u84 84),(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u93 Z1533 93),Z5100,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2338 45),Z6072,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3237,Z7545,Z3237,Z3237⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4615,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨Z1820,(R (R Z5345 u20 20) u84 84),Z1820,Z1820⟩,⟨(R u49 Z2526 49),(R Z6460 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3538,(R Z7749 u108 108),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z141,Z3738,Z141,Z141⟩,⟨(R u32 Z1209 32),Z4836,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u39 Z2039 39),Z5567,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2802,Z6753,Z2802,Z2802⟩⟩,⟨⟨(R u16 Z371 16),Z4000,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1409,Z4981,Z1409,Z1409⟩,⟨Z2235,Z5805,Z2235,Z2235⟩,⟨(R u124 Z3033 124),Z7008,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4296 u20 20) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 Z1594 93),Z5125,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2385 45),(R Z6208 u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3293,(R Z7638 u88 88),Z3293,Z3293⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4688,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1836,(R (R Z5389 u20 20) u84 84),Z1836,Z1836⟩,⟨Z2574,Z6520,Z2574,Z2574⟩,⟨Z3575,Z7784,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3582,Z7795,(R u1 Z7 1)⟩,⟨Z926,Z4707,Z926,Z926⟩,⟨Z1848,(R (R Z5403 u20 20) u84 84),Z1848,Z1848⟩,⟨(R u49 Z2579 49),Z6535,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3759,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u29 Z1267 29),Z4844,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u120 Z2068 120),Z5579,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2818 120),Z6763,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u71 Z386 71),Z4015,(R u71 Z386 71),(R u71 Z386 71)⟩,⟨(R u32 Z1414 32),Z4992,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2240 u108 108),Z5841,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3042,Z7029,Z3042,Z3042⟩⟩,⟨⟨(R u16 Z566 16),Z4315,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u32 Z1624 32),Z5132,(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R u109 Z2411 109),Z6228,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u124 Z3302 124),(R (R Z7645 u88 88) u108 108),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3632,(R Z7832 u108 108),(R u65 Z29 65)⟩,⟨(R Z985 u84 84),(R (R Z4752 u20 20) u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u109 Z1905 109),Z5438,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2628,Z6580,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z227 65),Z3810,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1327,Z4897,Z1327,Z1327⟩,⟨Z2133,Z5633,Z2133,Z2133⟩,⟨(R u120 (R Z2890 u88 88) 120),Z6830,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z478,Z4063,Z478,Z478⟩,⟨(R u29 Z1480 29),Z5040,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u45 Z2297 45),Z5946,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7312,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R u16 Z583 16),Z4415,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1730,Z5173,Z1730,Z1730⟩,⟨(R (R Z2484 u80 80) u108 108),Z6352,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3359,(R Z7681 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3679,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1111,(R (R Z4790 u20 20) u84 84),Z1111,Z1111⟩,⟨Z1962,Z5489,Z1962,Z1962⟩,⟨(R u113 Z2714 113),(R Z6640 u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z286,Z3861,Z286,Z286⟩,⟨Z1355,(R (R Z4939 u20 20) u84 84),Z1355,Z1355⟩,⟨Z2179,Z5679,Z2179,Z2179⟩,⟨(R Z2970 u60 60),Z6853,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z503,Z4151,Z503,Z503⟩,⟨(R u32 (R u29 Z1502 29) 32),(R (R Z5083 u20 20) u84 84),(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩,⟨(R u109 Z2325 109),Z6020,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3182,Z7530,Z3182,Z3182⟩⟩,⟨⟨Z696,Z4564,Z696,Z696⟩,⟨Z1789,(R (R Z5328 u20 20) u84 84),Z1789,Z1789⟩,⟨(R u113 Z2511 113),Z6416,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3498,Z7726,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3721,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1155,Z4814,Z1155,Z1155⟩,⟨(R u39 Z1998 39),Z5523,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u120 Z2772 120),Z6692,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u79 (R u71 Z334 71) 79),Z3886,(R u79 (R u71 Z334 71) 79),(R u79 (R u71 Z334 71) 79)⟩,⟨Z1386,Z4964,Z1386,Z1386⟩,⟨Z2209,Z5774,Z2209,Z2209⟩,⟨Z3018,Z6882,Z3018,Z3018⟩⟩,⟨⟨Z541,(R (R Z4274 u20 20) u84 84),Z541,Z541⟩,⟨Z1553,Z5106,Z1553,Z1553⟩,⟨(R u109 Z2359 109),Z6092,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3259,Z7587,Z3259,Z3259⟩⟩,⟨⟨(R u32 (R u16 Z794 16) 32),Z4652,(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,⟨Z1825,(R (R Z5354 u20 20) u84 84),Z1825,Z1825⟩,⟨(R u49 Z2531 49),(R Z6480 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3545,Z7758,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3591,(R Z7800 u108 108),(R u1 Z12 1)⟩,⟨(R Z930 u84 84),Z4733,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1856,(R (R Z5417 u20 20) u84 84),Z1856,Z1856⟩,⟨(R u49 Z2590 49),(R Z6544 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z174,Z3763,Z174,Z174⟩,⟨(R u93 Z1292 93),Z4861,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u120 Z2072 120),Z5593,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 Z2867 120),Z6797,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4027,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1437 u20 20) u60 60),Z4997,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2247,Z5852,Z2247,Z2247⟩,⟨(R u124 Z3079 124),Z7207,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u16 Z570 16),Z4335,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1659,Z5148,Z1659,Z1659⟩,⟨(R u109 (R u79 Z2424 79) 109),(R Z6248 u88 88),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3319,(R Z7651 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z35,Z3639,Z7847,Z35⟩,⟨(R u29 Z1044 29),Z4756,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1936,Z5447,Z1936,Z1936⟩,⟨(R (R Z2652 u20 20) u60 60),Z6596,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z261,Z3816,Z261,Z261⟩,⟨Z1335,Z4907,Z1335,Z1335⟩,⟨Z2147,Z5642,Z2147,Z2147⟩,⟨(R u49 Z2895 49),(R Z6841 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z486,Z4084,Z486,Z486⟩,⟨(R u93 Z1485 93),Z5046,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2307 45),Z5976,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3105,(R Z7382 u108 108),Z3105,Z3105⟩⟩,⟨⟨Z594,Z4447,Z594,Z594⟩,⟨Z1737,Z5181,Z1737,Z1737⟩,⟨(R u49 Z2490 49),Z6368,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3427,Z7691,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3684,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1119,(R (R Z4797 u20 20) u84 84),Z1119,Z1119⟩,⟨Z1969,Z5497,Z1969,Z1969⟩,⟨Z2734,(R Z6652 u108 108),Z2734,Z2734⟩⟩,⟨⟨Z290,Z3874,Z290,Z290⟩,⟨Z1359,(R (R Z4945 u20 20) u84 84),Z1359,Z1359⟩,⟨(R Z2184 u108 108),Z5692,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z2984 124),Z6857,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z508,Z4167,Z508,Z508⟩,⟨(R u29 Z1506 29),Z5089,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2331 45),Z6040,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3207,Z7538,Z3207,Z3207⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4584,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R Z1812 u103 103),(R (R Z5334 u20 20) u84 84),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2515 113),Z6432,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3506,(R Z7734 u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3726,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u71 Z1186 71),Z4821,(R u71 Z1186 71),(R u71 Z1186 71)⟩,⟨(R u39 (R Z2003 u7 7) 39),Z5531,(R u39 (R Z2003 u7 7) 39),(R u39 (R Z2003 u7 7) 39)⟩,⟨(R u120 Z2776 120),Z6705,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z353,Z3979,Z353,Z353⟩,⟨Z1396,Z4969,Z1396,Z1396⟩,⟨Z2214,Z5782,Z2214,Z2214⟩,⟨(R Z3024 u60 60),Z6992,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4280 u20 20) u84 84),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u29 Z1564 29),Z5113,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2363 109),Z6180,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3264,(R Z7605 u108 108),Z3264,Z3264⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4668,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1829,(R (R Z5375 u20 20) u84 84),Z1829,Z1829⟩,⟨(R u113 Z2552 113),(R Z6492 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3564,Z7770,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,Z7814,(R u65 Z21 65)⟩,⟨Z934,Z4738,Z934,Z934⟩,⟨(R Z1865 u108 108),Z5424,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2604 113),Z6560,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3774,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1309,Z4869,Z1309,Z1309⟩,⟨(R Z2078 u103 103),Z5612,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u120 Z2872 120),Z6817,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4043,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u124 Z1455 124),Z5019,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2255,Z5868,Z2255,Z2255⟩,⟨(R u124 Z3085 124),(R Z7258 u108 108),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z574,Z4351,Z574,Z574⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5155,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u16 Z2453 16),Z6264,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3333,(R Z7659 u88 88),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3647,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1076 93),Z4763,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1946,Z5453,Z1946,Z1946⟩,⟨(R u120 Z2660 120),Z6608,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z268,Z3830,Z268,Z268⟩,⟨Z1344,Z4912,Z1344,Z1344⟩,⟨Z2154,Z5665,Z2154,Z2154⟩,⟨(R u113 Z2934 113),Z6845,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z492,Z4103,Z492,Z492⟩,⟨(R u93 Z1490 93),(R (R Z5073 u20 20) u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2314 109),Z5992,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7504 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4480,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1756,Z5192,Z1756,Z1756⟩,⟨(R u49 Z2496 49),Z6384,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3455,Z7699,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1142 u88 88),Z4801,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1974,Z5509,Z1974,Z1974⟩,⟨(R Z2756 u56 56),Z6668,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z294,Z3878,Z294,Z294⟩,⟨Z1370,(R (R Z4951 u20 20) u84 84),Z1370,Z1370⟩,⟨(R Z2188 u108 108),Z5700,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z2988 124),(R Z6865 u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z512,(R (R Z4254 u20 20) u84 84),Z512,Z512⟩,⟨(R u29 Z1510 29),Z5095,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2335 45),Z6060,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3232,Z7542,Z3232,Z3232⟩⟩,⟨⟨(R Z722 u77 77),Z4599,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R Z1817 u103 103),(R (R Z5340 u20 20) u84 84),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2523 49),Z6448,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3533,Z7742,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1196 u88 88),Z4829,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u39 Z2034 39),Z5554,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2785,(R Z6724 u108 108),Z2785,Z2785⟩⟩,⟨⟨(R u16 Z367 16),Z3992,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1406,Z4974,Z1406,Z1406⟩,⟨Z2231,Z5800,Z2231,Z2231⟩,⟨(R u124 Z3030 124),Z7000,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4289 u20 20) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5120,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨Z2382,Z6196,Z2382,Z2382⟩,⟨(R u32 Z3280 32),(R Z7633 u88 88),(R u32 Z3280 32),(R u32 Z3280 32)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4675,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1833,(R (R Z5381 u20 20) u84 84),Z1833,Z1833⟩,⟨(R u113 Z2556 113),(R Z6508 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3570,(R Z7778 u108 108),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3616,(R Z7826 u108 108),(R u65 Z25 65)⟩,⟨(R Z959 u20 20),Z4744,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1869 u108 108),Z5433,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2614 113),Z6572,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3797,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1316,Z4884,Z1316,Z1316⟩,⟨(R u109 Z2115 109),Z5619,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2880 120),(R (R Z6822 u88 88) u108 108),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z466,Z4048,Z466,Z466⟩,⟨(R u29 Z1473 29),Z5027,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2264,(R Z5906 u88 88),Z2264,Z2264⟩,⟨(R u124 Z3093 124),(R Z7277 u108 108),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z579,Z4395,Z579,Z579⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5160,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2469,Z6280,Z2469,Z2469⟩,⟨Z3351,(R (R Z7668 u88 88) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3672,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1091,(R (R Z4785 u20 20) u84 84),Z1091,Z1091⟩,⟨Z1956,Z5476,Z1956,Z1956⟩,⟨(R u49 Z2682 49),Z6624,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z281,Z3854,Z281,Z281⟩,⟨Z1350,Z4919,Z1350,Z1350⟩,⟨Z2159,Z5673,Z2159,Z2159⟩,⟨Z2964,(R Z6849 u108 108),Z2964,Z2964⟩⟩,⟨⟨Z499,Z4130,Z499,Z499⟩,⟨(R u93 Z1497 93),(R (R Z5078 u20 20) u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2319 109),(R Z6004 u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3158,Z7521,Z3158,Z3158⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4554,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1762,(R (R Z5318 u20 20) u84 84),Z1762,Z1762⟩,⟨(R u113 Z2507 113),Z6400,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3489,(R Z7712 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3715,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1146,Z4808,Z1146,Z1146⟩,⟨(R u39 Z1982 39),Z5516,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R u120 Z2764 120),Z6681,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z298,Z3882,Z298,Z298⟩,⟨Z1382,Z4957,Z1382,Z1382⟩,⟨Z2197,Z5760,Z2197,Z2197⟩,⟨Z3011,Z6873,Z3011,Z3011⟩⟩,⟨⟨Z536,(R (R Z4261 u20 20) u84 84),Z536,Z536⟩,⟨(R u93 Z1534 93),Z5101,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2339 45),(R Z6076 u108 108),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3242,(R Z7546 u108 108),Z3242,Z3242⟩⟩,⟨⟨(R u32 (R u16 Z789 16) 32),Z4616,(R u32 (R u16 Z789 16) 32),(R u32 (R u16 Z789 16) 32)⟩,⟨Z1821,(R (R Z5347 u20 20) u84 84),Z1821,Z1821⟩,⟨(R u49 Z2527 49),(R Z6464 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3539,(R Z7750 u108 108),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z159,Z3739,Z159,Z159⟩,⟨(R u32 Z1215 32),Z4837,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2041,Z5570,Z2041,Z2041⟩,⟨(R u39 Z2807 39),Z6755,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z372,Z4004,Z372,Z372⟩,⟨Z1410,Z4982,Z1410,Z1410⟩,⟨(R Z2236 u108 108),Z5809,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3034 124),(R Z7009 u108 108),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4306 u20 20) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5126,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6212,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨(R u124 (R u120 Z3295 120) 124),(R Z7639 u88 88),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨Z883,Z4691,Z883,Z883⟩,⟨Z1837,(R (R Z5397 u20 20) u84 84),Z1837,Z1837⟩,⟨Z2575,Z6524,Z2575,Z2575⟩,⟨Z3577,Z7786,Z3577,Z3577⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34807 ok34807)
