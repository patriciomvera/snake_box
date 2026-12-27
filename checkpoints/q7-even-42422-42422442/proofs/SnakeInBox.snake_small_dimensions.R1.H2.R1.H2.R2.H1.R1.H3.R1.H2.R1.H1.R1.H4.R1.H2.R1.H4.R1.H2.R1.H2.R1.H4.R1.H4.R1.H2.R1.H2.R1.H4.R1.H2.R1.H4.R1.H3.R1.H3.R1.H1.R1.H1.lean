import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s31683 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878294295977984016) (lf 9076897090125446414440) (lf 57349)) (node (lf 127005875364007) (lf 123158724870216) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412634141899923931268) (lf 140754333892628) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 68726792478765) (lf 6051207674188580175886) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9740061023700435124228) (lf 774711505823563816) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130303739076749) (lf 7895981175048344272936) (lf 130303739076749) (lf 130303739076749)) (node (lf 15973564558) (lf 1130531062167699512) (lf 15973564558) (lf 15973564558)) (node (lf 974963) (lf 9076861015148939018260) (lf 974963) (lf 974963))) (node (node (lf 10671480967) (lf 100065222246416) (lf 10671480967) (lf 10671480967)) (node (lf 31339772698647) (lf 8264961095818015064110) (lf 31339772698647) (lf 31339772698647)) (node (lf 778315) (lf 1130534363923857512) (lf 778315) (lf 778315)) (node (lf 3211529) (lf 1098968476817080356) (lf 3211529) (lf 3211529))) (node (node (lf 1220745) (lf 95668115193886) (lf 1220745) (lf 1220745)) (node (lf 4362575925) (lf 1130533257969762312) (lf 4362575925) (lf 4362575925)) (node (lf 1892547) (lf 1153029265873731592) (lf 1892547) (lf 1892547)) (node (lf 3457357) (lf 1107986671322464312) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597575) (lf 13087522846) (lf 1597575) (lf 1597575)) (node (lf 57727112241161) (lf 7084306415907579953182) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166964745) (lf 828752501791981604) (lf 48933166964745) (lf 48933166964745)) (node (lf 130307497500845) (lf 828740402130911246) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 110512261177481) (lf 1135014319756378152) (lf 110512261177481) (lf 110512261177481)) (node (lf 1071952929991475342) (lf 9297969753449839362088) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309215443) (lf 1044942876092203076) (lf 16309215443) (lf 16309215443)) (node (lf 7986913337) (lf 8560117995003019984918) (lf 7986913337) (lf 7986913337))) (node (node (lf 9731956873) (lf 9297870661063897497616) (lf 9731956873) (lf 9731956873)) (node (lf 9076653869361651925142) (lf 9298023803242437673012) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956932425629850) (lf 140753461534830) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3408159) (lf 1153049058962374692) (lf 3408159) (lf 3408159))) (node (node (lf 12819095695) (lf 112161460944936) (lf 12819095695) (lf 12819095695)) (node (lf 4362592287) (lf 747682759690207244) (lf 4362592287) (lf 4362592287)) (node (lf 7852564549) (lf 639588118806249484) (lf 7852564549) (lf 7852564549)) (node (lf 3539291) (lf 1062957271447371844) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4630683653) (lf 12885450816) (lf 4630683653) (lf 4630683653)) (node (lf 128104447402121) (lf 7822203200455068467230) (lf 128104447402121) (lf 128104447402121)) (node (lf 13490487432) (lf 1130538757407031332) (lf 13490487432) (lf 13490487432)) (node (lf 17181819116) (lf 140747018469390) (lf 17181819116) (lf 17181819116))) (node (node (lf 112709673787531) (lf 819754099167117364) (lf 112709673787531) (lf 112709673787531)) (node (lf 3691421747) (lf 7896161319033439420456) (lf 3691421747) (lf 3691421747)) (node (lf 990909030104334484) (lf 129752774836294) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1711436585663037532) (lf 1107967979624792086) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 14295408787) (lf 6641611572038928285712) (lf 14295408787) (lf 14295408787)) (node (lf 106115288719541) (lf 9298113881832055013440) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510338135) (lf 639585919246123016) (lf 6510338135) (lf 6510338135)) (node (lf 3391789) (lf 91265371340838) (lf 3391789) (lf 3391789))) (node (node (lf 1466531) (lf 100067235512366) (lf 1466531) (lf 1466531)) (node (lf 4362592313) (lf 1098963530625744908) (lf 4362592313) (lf 4362592313)) (node (lf 7986815079) (lf 1153011673955860492) (lf 7986815079) (lf 7986815079)) (node (lf 3342697) (lf 129749620490310) (lf 3342697) (lf 3342697)))) (node (node (node (lf 2617319431) (lf 15033983072) (lf 2617319431) (lf 2617319431)) (node (lf 11745452171) (lf 7527172388865490616350) (lf 11745452171) (lf 11745452171)) (node (lf 100344237589254090412032012) (lf 1130533259983028262) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7852433461) (lf 747678907909849108) (lf 7852433461) (lf 7852433461))) (node (node (lf 25840603750411) (lf 954873083104755784) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702322573477) (lf 7527136367765052981292) (lf 134702322573477) (lf 134702322573477)) (node (lf 135254360342678) (lf 138004682096720) (lf 135254360342678) (lf 135254360342678)) (node (lf 17248821441) (lf 7231952429390097743908) (lf 17248821441) (lf 17248821441))) (node (node (lf 12282224791) (lf 7822239221555506102288) (lf 12282224791) (lf 12282224791)) (node (lf 1548467) (lf 1130493675550572552) (lf 1548467) (lf 1548467)) (node (lf 1585320401323098192) (lf 747672310840082440) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3506497) (lf 9076680890955053170744) (lf 3506497) (lf 3506497))) (node (node (lf 8412526040113757855906) (lf 105565330604086) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1613893) (lf 1130531059349127182) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 1062926485121712140) (lf 1908841) (lf 1908841)) (node (lf 3416479) (lf 134148203937872) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155655) (lf 878297594512916496) (lf 155655) (lf 155655)) (node (lf 8486322021408760414342) (lf 123158993305676) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12027736542807803314182) (lf 1130504671606538262) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16980484331) (lf 6125057700878335901710) (lf 16980484331) (lf 16980484331))) (node (node (lf 9740205152083120300038) (lf 878297596123529256) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1062952877763674252) (lf 7379481348182792060968) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750395977) (lf 1130534360702631992) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986667575) (lf 7231862349700968775702) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187857) (lf 116557896908816) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855654) (lf 7896071250339426730030) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810635) (lf 1071986464089030764) (lf 1810635) (lf 1810635)) (node (lf 3326217) (lf 1062939679261327396) (lf 3326217) (lf 3326217))) (node (node (lf 101165137297544) (lf 109961766567966) (lf 101165137297544) (lf 101165137297544)) (node (lf 8389107765) (lf 1130537656016338952) (lf 8389107765) (lf 8389107765)) (node (lf 1925283) (lf 140746615734280) (lf 1925283) (lf 1925283)) (node (lf 3375445) (lf 9076897063737167347768) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1335443) (lf 13087637548) (lf 1335443) (lf 1335443)) (node (lf 31338833158153) (lf 6420241643651337650206) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120437257) (lf 90170355925028) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960495) (lf 9002839848374808018958) (lf 7449960495) (lf 7449960495))) (node (node (lf 1006739467) (lf 864785697394393132) (lf 1006739467) (lf 1006739467)) (node (lf 4362461229) (lf 7896026211044618059816) (lf 4362461229) (lf 4362461229)) (node (lf 64327403610181) (lf 1098986071620747332) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852597337) (lf 882787995705966614) (lf 7852597337) (lf 7852597337))) (node (node (lf 1543675923) (lf 7084306408210998558736) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 9298167918430513791028) (lf 1515577) (lf 1515577)) (node (lf 8389402717) (lf 5239505895649074839560) (lf 8389402717) (lf 8389402717)) (node (lf 3178789) (lf 828753595599355942) (lf 3178789) (lf 3178789))) (node (node (lf 1581215) (lf 138549740404776) (lf 1581215) (lf 1581215)) (node (lf 516151) (lf 882790748511567884) (lf 516151) (lf 516151)) (node (lf 16443580645) (lf 666609716033650700) (lf 16443580645) (lf 16443580645)) (node (lf 3440993) (lf 1062957271447437380) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074084997) (lf 13423370312) (lf 11074084997) (lf 11074084997)) (node (lf 128105521160329) (lf 7527082316872943042590) (lf 128105521160329) (lf 128105521160329)) (node (lf 127556839309448) (lf 1130504672680280102) (lf 127556839309448) (lf 127556839309448)) (node (lf 16577896691) (lf 1153049057485979662) (lf 16577896691) (lf 16577896691))) (node (node (lf 112711552868493) (lf 864791194952532022) (lf 112711552868493) (lf 112711552868493)) (node (lf 16308936883) (lf 7084333445201925619756) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269653250196) (lf 134150821412934) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 141304224719069) (lf 9076861016248450646038) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14295670933) (lf 7822203192758487072784) (lf 14295670933) (lf 14295670933)) (node (lf 12953526455) (lf 9298077857433082495048) (lf 12953526455) (lf 12953526455)) (node (lf 6376054815) (lf 675614716802023432) (lf 6376054815) (lf 6376054815)) (node (lf 3195187) (lf 1107976775717814310) (lf 3195187) (lf 3195187))) (node (node (lf 88255274378863047984037892) (lf 116559910174766) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17248559295) (lf 140747891376140) (lf 17248559295) (lf 17248559295)) (node (lf 7449927751) (lf 828739303156154380) (lf 7449927751) (lf 7449927751)) (node (lf 3211631) (lf 127550328864838) (lf 3211631) (lf 3211631)))) (node (node (node (lf 4764852231) (lf 756694358199435294) (lf 4764852231) (lf 4764852231)) (node (lf 1417261) (lf 9298077834343338311710) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 1130538757541249062) (lf 121509793800333) (lf 121509793800333)) (node (lf 134706483601589) (lf 828743701202665492) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 9961448981879765196810) (lf 963882483530252364) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 134702591025317) (lf 7822320301741961707564) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106603593) (lf 127553751547992) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195139) (lf 8560118002699601379364) (lf 3195139) (lf 3195139))) (node (node (lf 14429905047) (lf 8265006115321614434320) (lf 14429905047) (lf 14429905047)) (node (lf 1564851) (lf 1130504670667014152) (lf 1564851) (lf 1564851)) (node (lf 843877) (lf 1153012773199069192) (lf 843877) (lf 843877)) (node (lf 3195205) (lf 1098979471933358136) (lf 3195205) (lf 3195205))) (node (node (lf 1368103) (lf 117659958689846) (lf 1368103) (lf 1368103)) (node (lf 97926090784102505085681668) (lf 747682760227078164) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257833) (lf 1062926485121794060) (lf 15638257833) (lf 15638257833)) (node (lf 3539325) (lf 1099005860212703312) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1106053) (lf 864780748316999696) (lf 1106053) (lf 1106053)) (node (lf 31338833174565) (lf 138552693194836) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120453701) (lf 1044920335768289302) (lf 44535120453701) (lf 44535120453701)) (node (lf 16980484325) (lf 738668409583337486) (lf 16980484325) (lf 16980484325))) (node (node (lf 11342520455) (lf 900812289282998307) (lf 11342520455) (lf 11342520455)) (node (lf 3154436111) (lf 8264925063722461151272) (lf 3154436111) (lf 3154436111)) (node (lf 1513262256791060552) (lf 140749837656120) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 135805928259798) (lf 8560027923010472411158) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 44531361898505) (lf 6198817656675055681552) (lf 44531361898505) (lf 44531361898505)) (node (lf 101717107859607) (lf 7896107279136445759534) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827019) (lf 1108015258624950299) (lf 1827019) (lf 1827019)) (node (lf 3211535) (lf 140748494864420) (lf 3211535) (lf 3211535))) (node (node (lf 1269899) (lf 123155906297886) (lf 1269899) (lf 1269899)) (node (lf 16980123837) (lf 140754333794312) (lf 16980123837) (lf 16980123837)) (node (lf 1876069) (lf 1107960283043332104) (lf 1876069) (lf 1876069)) (node (lf 3424599) (lf 107758045675588) (lf 3424599) (lf 3424599)))) (node (node (node (lf 872488965) (lf 12080021539) (lf 872488965) (lf 872488965)) (node (lf 7046897705) (lf 7527046288075924013086) (lf 7046897705) (lf 7046897705)) (node (lf 57730333810761) (lf 137999715860516) (lf 57730333810761) (lf 57730333810761)) (node (lf 1958119) (lf 78070694854670) (lf 1958119) (lf 1958119))) (node (node (lf 13624254603) (lf 1008900885470511148) (lf 13624254603) (lf 13624254603)) (node (lf 4362461201) (lf 8265006128515753967656) (lf 4362461201) (lf 4362461201)) (node (lf 102762974726248130400632900) (lf 140750642962500) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1693418338862825528) (lf 82469278236694) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 14161191059) (lf 7895963147455695224848) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558569) (lf 7896071254737473241142) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101305045) (lf 630578719991365640) (lf 15101305045) (lf 15101305045)) (node (lf 3309861) (lf 8707691956389057855526) (lf 3309861) (lf 3309861))) (node (node (lf 1843393) (lf 105564659515436) (lf 1843393) (lf 1843393)) (node (lf 12953575607) (lf 85221547048972) (lf 12953575607) (lf 12953575607)) (node (lf 15906676933) (lf 9076473701182937939980) (lf 15906676933) (lf 15906676933)) (node (lf 3539297) (lf 140750642413636) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13221601413) (lf 14227767363) (lf 13221601413) (lf 13221601413)) (node (lf 8560118005452542083208) (lf 7084369466302363254814) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1925323) (lf 137999849930790) (lf 1925323) (lf 1925323)) (node (lf 16577880243) (lf 675621313871790100) (lf 16577880243) (lf 16577880243))) (node (node (lf 7527046280383705464964) (lf 954868685058244672) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8929043885775664726162) (lf 8264925065921484406828) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426915254295) (lf 17181139014) (lf 65426915254295) (lf 65426915254295)) (node (lf 9445872513899808129212) (lf 747687702794911780) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10256632915856606773254) (lf 7379508356586416799760) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12416622761) (lf 9298122895628379537484) (lf 12416622761) (lf 12416622761)) (node (lf 1827031) (lf 738665111585325064) (lf 1827031) (lf 1827031)) (node (lf 3211577) (lf 1153049059096592422) (lf 3211577) (lf 3211577))) (node (node (lf 125905692598437) (lf 100067638165556) (lf 125905692598437) (lf 125905692598437)) (node (lf 1153027620231151800) (lf 828747553117241358) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6912794663) (lf 882782497476739084) (lf 6912794663) (lf 6912794663)) (node (lf 3482023) (lf 135247849783366) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9597689991) (lf 864780749256523806) (lf 9597689991) (lf 9597689991)) (node (lf 7315234853) (lf 9298122870339612098590) (lf 7315234853) (lf 7315234853)) (node (lf 1062962225558880396) (lf 1130511270958104632) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 134705544077493) (lf 882786896194338836) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 9731956871) (lf 1135023667417153620) (lf 9731956871) (lf 9731956871)) (node (lf 6936804533563976614036) (lf 8265060173910305767468) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973401673) (lf 130852286480472) (lf 5973401673) (lf 5973401673)) (node (lf 3293443) (lf 1153022670682914852) (lf 3293443) (lf 3293443))) (node (node (lf 118209782145159) (lf 7896107262643771342864) (lf 118209782145159) (lf 118209782145159)) (node (lf 1466539) (lf 137997836664840) (lf 1466539) (lf 1466539)) (node (lf 843811) (lf 8560117987306438590472) (lf 843811) (lf 843811)) (node (lf 3162439) (lf 1062950674377605176) (lf 3162439) (lf 3162439))) (node (node (lf 88859811120682653817520134) (lf 112163071557696) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125907840344261) (lf 85222083837972) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638012073) (lf 1062926485121859596) (lf 15638012073) (lf 15638012073)) (node (lf 3441023) (lf 140753863868496) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1597573) (lf 963877532305375248) (lf 1597573) (lf 1597573)) (node (lf 2751782921) (lf 6346436652957855711262) (lf 2751782921) (lf 2751782921)) (node (lf 48933703852103) (lf 1130538756467507222) (lf 48933703852103) (lf 48933703852103)) (node (lf 16980484269) (lf 9076536752677232869390) (lf 16980484269) (lf 16980484269))) (node (node (lf 11342520453) (lf 954870334661230632) (lf 11342520453) (lf 11342520453)) (node (lf 131403384971407) (lf 7379508369780556333096) (lf 131403384971407) (lf 131403384971407)) (node (lf 5839167571) (lf 107762542051396) (lf 5839167571) (lf 5839167571)) (node (lf 135805122822326) (lf 9076545764274534137878) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 5435957261) (lf 6715326490739862650896) (lf 5435957261) (lf 5435957261)) (node (lf 135802505322663) (lf 7527091336166825705524) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056403) (lf 1099009161364930670) (lf 2056403) (lf 2056403)) (node (lf 3162391) (lf 1107975676206186532) (lf 3162391) (lf 3162391))) (node (node (lf 10551960982613777399830) (lf 98967321215016) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1135012671898681516) (lf 1130484879725854732) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 7047258149) (lf 9076861008551869251592) (lf 7047258149) (lf 7047258149)) (node (lf 3359067) (lf 1107993268392083524) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1409392645) (lf 12215148598) (lf 1409392645) (lf 1409392645)) (node (lf 92919941079177) (lf 6715398556030482104350) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527527676485877828) (lf 1130533259848810532) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 17248936173) (lf 140747018387470) (lf 17248936173) (lf 17248936173))) (node (node (lf 1155085) (lf 878301994572759086) (lf 1155085) (lf 1155085)) (node (lf 4362412049) (lf 9298059825442386935848) (lf 4362412049) (lf 4362412049)) (node (lf 134705007206597) (lf 10402594886) (lf 134705007206597) (lf 134705007206597)) (node (lf 2072827) (lf 140747555340310) (lf 2072827) (lf 2072827))) (node (node (lf 1243039680132456466) (lf 6715389541134645952528) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 4362543157) (lf 7822320312737077985344) (lf 4362543157) (lf 4362543157)) (node (lf 16980353237) (lf 9076428662987640897544) (lf 16980353237) (lf 16980353237)) (node (lf 3227943) (lf 882796792335859750) (lf 3227943) (lf 3227943))) (node (node (lf 417827) (lf 117659287601196) (lf 417827) (lf 417827)) (node (lf 12819292319) (lf 1130531059214909452) (lf 12819292319) (lf 12819292319)) (node (lf 15369543845) (lf 738667310071709708) (lf 15369543845) (lf 15369543845)) (node (lf 3342691) (lf 9076861041537218084932) (lf 3342691) (lf 3342691)))) (node (node (node (lf 7231862348606289805445) (lf 14362001475) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3154485291) (lf 7527136360068471586846) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162629) (lf 137999850078246) (lf 59928820162629) (lf 59928820162629)) (node (lf 8389566579) (lf 738671708118220820) (lf 8389566579) (lf 8389566579))) (node (node (lf 1171471) (lf 1135012670153392192) (lf 1171471) (lf 1171471)) (node (lf 64325255864357) (lf 8264952087519248678956) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116164759) (lf 127553751547984) (lf 135804116164759) (lf 135804116164759)) (node (lf 210014103650366) (lf 8707610890496253411364) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 10256777044239291965446) (lf 9297969740255699828752) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 499763) (lf 698136016694919176) (lf 499763) (lf 499763)) (node (lf 12986944728738600517712) (lf 1153011673687425032) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522875) (lf 882806687403638840) (lf 3522875) (lf 3522875))) (node (node (lf 99517413499013) (lf 116560312827956) (lf 99517413499013) (lf 99517413499013)) (node (lf 680003) (lf 137998239318030) (lf 680003) (lf 680003)) (node (lf 16577847527) (lf 9076680866765797359628) (lf 16577847527) (lf 16577847527)) (node (lf 3187075) (lf 1108015258624950342) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208351879) (lf 954849988058832926) (lf 11208351879) (lf 11208351879)) (node (lf 95119232770189) (lf 7084324435803647606824) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040681615) (lf 138001057972280) (lf 16040681615) (lf 16040681615)) (node (lf 1103514964915290292) (lf 1098959680724140052) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 96217938911371) (lf 92368640737296) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857884217955877012) (lf 9297969756748374245422) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288969) (lf 17181925464) (lf 6510288969) (lf 6510288969)) (node (lf 3449251) (lf 90165322760228) (lf 3449251) (lf 3449251))) (node (node (lf 12416376981) (lf 7896161305839299887120) (lf 12416376981) (lf 12416376981)) (node (lf 2056363) (lf 137997836812296) (lf 2056363) (lf 2056363)) (node (lf 1876163) (lf 882780298453483528) (lf 1876163) (lf 1876163)) (node (lf 3293511) (lf 1044936275599753272) (lf 3293511) (lf 3293511))) (node (node (lf 127005338443943) (lf 138551351017536) (lf 127005338443943) (lf 127005338443943)) (node (lf 125908377247941) (lf 1062934734143586324) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040943787) (lf 9003056020057410568204) (lf 16040943787) (lf 16040943787)) (node (lf 9664225296) (lf 1108015258624950360) (lf 9664225296) (lf 9664225296)))))) (node (node (node (node (node (lf 90117) (lf 774708755769425936) (lf 9076870070726705397868) (lf 90117)) (node (lf 6715398561535624495238) (lf 138551887888456) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8412670170696942895236) (lf 747682760361295894) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 68726792429613) (lf 675618014128947214) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9740205138888510980100) (lf 774711499381112872) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 846771849111306380) (lf 6641611585233067819048) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130856783528078) (lf 1062950677531951160) (lf 130856783528078) (lf 130856783528078)) (node (lf 974951) (lf 1153055654958497812) (lf 974951) (lf 974951))) (node (node (lf 11745222791) (lf 105562780467216) (lf 11745222791) (lf 11745222791)) (node (lf 65424767508519) (lf 7379562416274619760686) (lf 65424767508519) (lf 65424767508519)) (node (lf 12765570287955020955674) (lf 1130537662458789992) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3227913) (lf 1107975676206039076) (lf 3227913) (lf 3227913))) (node (node (lf 1515669) (lf 98966650126366) (lf 1515669) (lf 1515669)) (node (lf 4362575917) (lf 1071941932593037320) (lf 4362575917) (lf 4362575917)) (node (lf 1892515) (lf 74772159971336) (lf 1892515) (lf 1892515)) (node (lf 3178833) (lf 9003056044246666379320) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1204363) (lf 11275624488) (lf 1204363) (lf 1204363)) (node (lf 3825541157) (lf 7895963155152276619294) (lf 3825541157) (lf 3825541157)) (node (lf 57729259986953) (lf 1130504672546062372) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127393965) (lf 828740402667782158) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13490266249) (lf 783720904101576748) (lf 13490266249) (lf 13490266249)) (node (lf 1071961176664260750) (lf 7379517376979811090472) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430134419) (lf 1130531062973005892) (lf 14430134419) (lf 14430134419)) (node (lf 7986815065) (lf 9002839852772854530070) (lf 7986815065) (lf 7986815065))) (node (node (lf 9731940489) (lf 6346436645261274316816) (lf 9731940489) (lf 9731940489)) (node (lf 9076626847213796245654) (lf 7896107282434980642868) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810525) (lf 140754334629998) (lf 1810525) (lf 1810525)) (node (lf 3440927) (lf 9076861023945032040484) (lf 3440927) (lf 3440927))) (node (node (lf 14966579343) (lf 116559507521576) (lf 14966579343) (lf 14966579343)) (node (lf 532543) (lf 1130494775330652172) (lf 532543) (lf 532543)) (node (lf 7852564517) (lf 9076437672385918910476) (lf 7852564517) (lf 7852564517)) (node (lf 3318163) (lf 1098986069003206724) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 13087801408) (lf 4630814725) (lf 4630814725)) (node (lf 101716168319113) (lf 7895990176750040891422) (lf 101716168319113) (lf 101716168319113)) (node (lf 127556839309448) (lf 140748495478820) (lf 127556839309448) (lf 127556839309448)) (node (lf 17181819112) (lf 1044913185855569934) (lf 17181819112) (lf 17181819112))) (node (node (lf 112711552835723) (lf 864790095440904244) (lf 112711552835723) (lf 112711552835723)) (node (lf 92487031301390908245950482) (lf 8265096200508301541416) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1098999269653364884) (lf 138004547862598) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1711436585662906428) (lf 140747555405846) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 117110136283283) (lf 6715398548333900709904) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107974313) (lf 8265105220901695832128) (lf 101717107974313) (lf 101717107974313)) (node (lf 794719) (lf 639585919782993928) (lf 794719) (lf 794719)) (node (lf 3178801) (lf 1044926379995103270) (lf 3178801) (lf 3178801))) (node (node (lf 1351717) (lf 105564793733166) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702584) (lf 1130537656284774412) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047274567) (lf 747674509326467084) (lf 7047274567) (lf 7047274567)) (node (lf 3195245) (lf 134148203872326) (lf 3195245) (lf 3195245)))) (node (node (node (lf 4764803079) (lf 16912769148) (lf 4764803079) (lf 4764803079)) (node (lf 15772016811) (lf 7896107270340352737310) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939109294114947084) (lf 1071947981182058534) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727329169461) (lf 8560036929110215540756) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 81604190059559036492267526) (lf 954873085252239432) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 134702322573461) (lf 7822284272944942678060) (lf 134702322573461) (lf 134702322573461)) (node (lf 135254830145686) (lf 138005084799056) (lf 135254830145686) (lf 135254830145686)) (node (lf 141304157438144) (lf 828752496087728164) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 14429708439) (lf 7896026197850478526480) (lf 14429708439) (lf 14429708439)) (node (lf 1548459) (lf 747682759421771784) (lf 1548459) (lf 1548459)) (node (lf 17248821471) (lf 8560036922513145774088) (lf 17248821471) (lf 17248821471)) (node (lf 3522881) (lf 101160439038008) (lf 3522881) (lf 3522881))) (node (node (lf 8412490009117514285188) (lf 109963377180726) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 46734412161093) (lf 1062934733740933134) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047028777) (lf 1107962482066505740) (lf 7047028777) (lf 7047028777)) (node (lf 3441021) (lf 135247849783376) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 155659) (lf 810737552788455440) (lf 155659) (lf 155659)) (node (lf 8486322024707295297670) (lf 138552156323916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821732469624815622) (lf 85222218055702) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726093) (lf 6789140487533087719438) (lf 15906726093) (lf 15906726093))) (node (node (lf 9740205152083120300036) (lf 819747502097350696) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 8707709974640019669132) (lf 7527055300772736909352) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388905489) (lf 1130537659237564472) (lf 44535388905489) (lf 44535388905489)) (node (lf 7986667575) (lf 738672806958759958) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140973581) (lf 117657408552976) (lf 1140973581) (lf 1140973581)) (node (lf 93696104730989123407855638) (lf 8265006131814288850990) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056413) (lf 1130534364192292972) (lf 2056413) (lf 2056413)) (node (lf 3195149) (lf 1071946878650286116) (lf 3195149) (lf 3195149))) (node (node (lf 253979) (lf 112160789856286) (lf 253979) (lf 253979)) (node (lf 8389107757) (lf 1107970729612066824) (lf 8389107757) (lf 8389107757)) (node (lf 1990851) (lf 74772696924168) (lf 1990851) (lf 1990851)) (node (lf 3391829) (lf 1153055657374416952) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597587) (lf 11678277678) (lf 1597587) (lf 1597587)) (node (lf 57728185999397) (lf 6715389548831227346974) (lf 57728185999397) (lf 57728185999397)) (node (lf 57730333745221) (lf 137999715713060) (lf 57730333745221) (lf 57730333745221)) (node (lf 1648378493627318318) (lf 9076626824669780443150) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 2885804043) (lf 900814488306475052) (lf 2885804043) (lf 2885804043)) (node (lf 3154485265) (lf 8264961092519480180776) (lf 3154485265) (lf 3154485265)) (node (lf 48933972254741) (lf 1130537660042870852) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852597305) (lf 882787996242837526) (lf 7852597305) (lf 7852597305))) (node (node (lf 3422740499) (lf 7379454313390888255504) (lf 3422740499) (lf 3422740499)) (node (lf 35737953558581) (lf 7379562420672666271798) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241820749) (lf 6124949611188743929864) (lf 6241820749) (lf 6241820749)) (node (lf 3195173) (lf 828753596270444582) (lf 3195173) (lf 3195173))) (node (node (lf 1843359) (lf 95669054717996) (lf 1843359) (lf 1843359)) (node (lf 4228243487) (lf 1130511268005314572) (lf 4228243487) (lf 4228243487)) (node (lf 15638241477) (lf 6051207673089068548108) (lf 15638241477) (lf 15638241477)) (node (lf 3473761) (lf 1071964470836396100) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13221568645) (lf 13690830915) (lf 13221568645) (lf 13221568645)) (node (lf 828755251310133384) (lf 7822230222052832739358) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1679563) (lf 882796796832153638) (lf 1679563) (lf 1679563)) (node (lf 16443662547) (lf 9076861011850404134926) (lf 16443662547) (lf 16443662547))) (node (node (lf 112711552835717) (lf 900827140072210486) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388627) (lf 7379481350381815316524) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 138005084799046) (lf 1761367) (lf 1761367)) (node (lf 9445872513900345131228) (lf 1153055655092715542) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 954862087049461892) (lf 7895990169053459496976) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12416639145) (lf 7896161336625625464904) (lf 12416639145) (lf 12416639145)) (node (lf 778271) (lf 6125057697579801018376) (lf 778271) (lf 778271)) (node (lf 3277107) (lf 8781695105466144456742) (lf 3277107) (lf 3277107))) (node (node (lf 88255274414891845003001860) (lf 117659421818926) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953559225) (lf 698139315632504846) (lf 12953559225) (lf 12953559225)) (node (lf 7449927719) (lf 8707691942095406694412) (lf 7449927719) (lf 7449927719)) (node (lf 3285391) (lf 129749620555846) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617434119) (lf 878294296917508126) (lf 2617434119) (lf 2617434119)) (node (lf 3020251173) (lf 7896161313535881281566) (lf 3020251173) (lf 3020251173)) (node (lf 130305886822541) (lf 140748629696550) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104664461525) (lf 8560117993903508357140) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9961448981879765196806) (lf 1135019269370642508) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 134702591025301) (lf 9298059827641410191404) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973401685) (lf 138004279394392) (lf 5973401685) (lf 5973401685)) (node (lf 3219847) (lf 8707691955289546227748) (lf 3219847) (lf 3219847))) (node (node (lf 118209782145171) (lf 9298023783451228373008) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564843) (lf 882790748243132424) (lf 1564843) (lf 1564843)) (node (lf 942181) (lf 7231952413996934955016) (lf 942181) (lf 942181)) (node (lf 3227973) (lf 1107986671322316856) (lf 3227973) (lf 3227973))) (node (node (lf 30239724216359) (lf 123157516910646) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681079912863791333380) (lf 828747553519894548) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241481) (lf 1098955282677628940) (lf 15638241481) (lf 15638241481)) (node (lf 3359103) (lf 1108013059601662032) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1138821) (lf 900799095143424016) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 123159664394326) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166964805) (lf 1130531059885998102) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676941) (lf 738668410120208398) (lf 15906676941) (lf 15906676941))) (node (node (lf 13490004103) (lf 900812295390167080) (lf 13490004103) (lf 13490004103)) (node (lf 7449468967) (lf 9297942731852075089960) (lf 7449468967) (lf 7449468967)) (node (lf 1513254010118275088) (lf 140754334187576) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 135805928259766) (lf 6789149499130388987926) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 5435957263) (lf 6346391609265000529936) (lf 5435957263) (lf 5435957263)) (node (lf 135802102669479) (lf 9298113871936450363438) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056415) (lf 1108015261108060268) (lf 2056415) (lf 2056415)) (node (lf 3244303) (lf 1044925280483475492) (lf 3244303) (lf 3244303))) (node (node (lf 1302559) (lf 138549069316126) (lf 1302559) (lf 1302559)) (node (lf 12685058221) (lf 698136016963354636) (lf 12685058221) (lf 12685058221)) (node (lf 7315726437) (lf 140746615816200) (lf 7315726437) (lf 7315726437)) (node (lf 3490135) (lf 1044942872669372484) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1409359877) (lf 12080930868) (lf 1409359877) (lf 1409359877)) (node (lf 7046766601) (lf 7822194193255813709854) (lf 7046766601) (lf 7046766601)) (node (lf 48933703852041) (lf 1044925283906158628) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911023) (lf 78071231725582) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476787339) (lf 1135001675037114412) (lf 11476787339) (lf 11476787339)) (node (lf 4362444841) (lf 7527172394363048755240) (lf 4362444841) (lf 4362444841)) (node (lf 102762974726248130400632852) (lf 140754334285892) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1693418338862694456) (lf 1044917583901933590) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 14161436819) (lf 9297915697060171284496) (lf 14161436819) (lf 14161436819)) (node (lf 4362543159) (lf 8265006136212335362102) (lf 4362543159) (lf 4362543159)) (node (lf 15101305037) (lf 630578720528236552) (lf 15101305037) (lf 15101305037)) (node (lf 3326245) (lf 9002839861568947552294) (lf 3326245) (lf 3326245))) (node (node (lf 123158188507280) (lf 109962706092076) (lf 123158188507280) (lf 123158188507280)) (node (lf 12953575599) (lf 137998105182220) (lf 12953575599) (lf 12953575599)) (node (lf 15906676901) (lf 6125057699778824273932) (lf 15906676901) (lf 15906676901)) (node (lf 3162467) (lf 8707908145663846449220) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11074183301) (lf 14228676692) (lf 11074183301) (lf 11074183301)) (node (lf 1044936279962468488) (lf 7379517371482252951582) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1663115) (lf 91269867634726) (lf 1663115) (lf 1663115)) (node (lf 16309182643) (lf 6125057704176870785044) (lf 16309182643) (lf 16309182643))) (node (node (lf 918828891648401546) (lf 963875884313002048) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1482805) (lf 7084360466799689891884) (lf 1482805) (lf 1482805)) (node (lf 65426780905495) (lf 17181925446) (lf 65426780905495) (lf 65426780905495)) (node (lf 9335178535360133824700) (lf 747687703466000420) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10256777031044682629126) (lf 7527082309176361648144) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953526441) (lf 9298167936022699835476) (lf 12953526441) (lf 12953526441)) (node (lf 14967038111) (lf 8560027915313891016712) (lf 14967038111) (lf 14967038111)) (node (lf 3277113) (lf 9076861025044543668262) (lf 3277113) (lf 3277113))) (node (node (lf 99517145063557) (lf 105565196386356) (lf 99517145063557) (lf 99517145063557)) (node (lf 565315) (lf 1130504671069667342) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 882782498147827724) (lf 16040927463) (lf 16040927463)) (node (lf 3252619) (lf 17180590150) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10134560903) (lf 900827138461597726) (lf 10134560903) (lf 10134560903)) (node (lf 7315234829) (lf 6420241649148895789096) (lf 7315234829) (lf 7315234829)) (node (lf 1062970472097464460) (lf 101165472202808) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1135041812513980628) (lf 81369766608916) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 96217938927759) (lf 1008923977362178134) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002857885867424759972) (lf 9298077842039919706156) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287332425) (lf 138004682096728) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326211) (lf 882795691616272420) (lf 3326211) (lf 3326211))) (node (node (lf 7896026205551422750854) (lf 8265042144118633463824) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1466523) (lf 85221278613512) (lf 1466523) (lf 1466523)) (node (lf 106994141370981130044981282) (lf 8707691939896383438856) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211591) (lf 1071957873766563896) (lf 3211591) (lf 3211591))) (node (node (lf 88859811120685952352403462) (lf 116561118134336) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713432342661) (lf 137998642053140) (lf 112713432342661) (lf 112713432342661)) (node (lf 1049465172316979368) (lf 1098955282677694476) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3506559) (lf 1099005860212703320) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1138823) (lf 1134996725959720976) (lf 1138823) (lf 1138823)) (node (lf 7046766631) (lf 6420223629252828135454) (lf 7046766631) (lf 7046766631)) (node (lf 57729796874311) (lf 140754333909014) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906480301) (lf 6789149494732342476814) (lf 15906480301) (lf 15906480301))) (node (node (lf 13490004101) (lf 963877533915988008) (lf 13490004101) (lf 13490004101)) (node (lf 131403384938639) (lf 7527082322370501181480) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430150867) (lf 138001863278660) (lf 14430150867) (lf 14430150867)) (node (lf 1112522164304265398) (lf 828744799506333718) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 5435957257) (lf 7084261372214724771856) (lf 5435957257) (lf 5435957257)) (node (lf 135801968320663) (lf 8264961099116549947444) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728667) (lf 1130537662861443182) (lf 1728667) (lf 1728667)) (node (lf 3211543) (lf 140748494929956) (lf 3211543) (lf 3211543))) (node (node (lf 10551960982613777399822) (lf 100066832859176) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564735) (lf 698140415009931276) (lf 1564735) (lf 1564735)) (node (lf 7852630117) (lf 1153055654153191432) (lf 7852630117) (lf 7852630117)) (node (lf 3391835) (lf 140750642266180) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483134469) (lf 12214362166) (lf 2483134469) (lf 2483134469)) (node (lf 128104447402149) (lf 7084333437505344225310) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135754527527676485861384) (lf 1071946881670430756) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 17248936169) (lf 78071231807502) (lf 17248936169) (lf 17248936169))) (node (node (lf 42334217707533) (lf 864786796906020910) (lf 42334217707533) (lf 42334217707533)) (node (lf 1369129474180087848) (lf 7822338313941447966760) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 121510330671253) (lf 16845045830) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056435) (lf 1044917583902081046) (lf 2056435) (lf 2056435))) (node (node (lf 10182981059645083369476) (lf 7084324422609508073488) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3825639465) (lf 7896107289032050409536) (lf 3825639465) (lf 3825639465)) (node (lf 16980353229) (lf 1152998479547695112) (lf 16980353229) (lf 16980353229)) (node (lf 3260711) (lf 91265371258918) (lf 3260711) (lf 3260711))) (node (node (lf 1351843) (lf 123156845821996) (lf 1351843) (lf 1351843)) (node (lf 12819226783) (lf 1062934733606715404) (lf 12819226783) (lf 12819226783)) (node (lf 9003074085041038983332) (lf 738667310608580620) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178857) (lf 1153055658179723332) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1105927) (lf 14362894422) (lf 1105927) (lf 1105927)) (node (lf 11745468587) (lf 7822284265248361283614) (lf 11745468587) (lf 11745468587)) (node (lf 44535388872717) (lf 1044926383417786406) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727329415253) (lf 738671708655091732) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 17043571204107) (lf 918844280247222307) (lf 17043571204107) (lf 17043571204107)) (node (lf 64324987297813) (lf 7822239236948668891180) (lf 64324987297813) (lf 64324987297813)) (node (lf 135254830145746) (lf 138004279394384) (lf 135254830145746) (lf 135254830145746)) (node (lf 1720439936224313406) (lf 9002758795676143108132) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 10671546515) (lf 7084369458605781860368) (lf 10671546515) (lf 10671546515)) (node (lf 516147) (lf 1130484879457419272) (lf 516147) (lf 516147)) (node (lf 1585320401457348696) (lf 6789149491433807593480) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3350935) (lf 882806687940509752) (lf 3350935) (lf 3350935))) (node (node (lf 125906229502117) (lf 117659824472116) (lf 125906229502117) (lf 125906229502117)) (node (lf 1614019) (lf 85221681266702) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 76971183226892) (lf 16040911015) (lf 16040911015)) (node (lf 3219847) (lf 127550328864848) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208417415) (lf 963857187447791646) (lf 11208417415) (lf 11208417415)) (node (lf 130303739125925) (lf 7379472340983537303592) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040845455) (lf 101165472350264) (lf 16040845455) (lf 16040845455)) (node (lf 9298262528114529304756) (lf 1044916484390453268) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10671480971) (lf 94567664025616) (lf 10671480971) (lf 10671480971)) (node (lf 9002857885867424645268) (lf 7084369475098456277038) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12691792317210438565960) (lf 1062977065811017832) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3547567) (lf 90165859631140) (lf 3547567) (lf 3547567))) (node (node (lf 1237129) (lf 9298113855443775946768) (lf 1237129) (lf 1237129)) (node (lf 2056347) (lf 1044920334828765192) (lf 2056347) (lf 2056347)) (node (lf 1876131) (lf 882780299124572168) (lf 1876131) (lf 1876131)) (node (lf 3342663) (lf 1062950674377670712) (lf 3342663) (lf 3342663))) (node (node (lf 100616656707719) (lf 112163608428616) (lf 100616656707719) (lf 100616656707719)) (node (lf 117111747289221) (lf 1130533258775068692) (lf 117111747289221) (lf 117111747289221)) (node (lf 9224444023324234301610) (lf 9076861010750892507148) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 13087408144) (lf 1108019656671527000) (lf 13087408144) (lf 13087408144)))))) (node (node (node (node (node (lf 155653) (lf 774698305241579536) (lf 9076897092324469669996) (lf 155653)) (node (lf 8486322024707362447522) (lf 116561923440716) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8412670172895966150788) (lf 1130494776001740822) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 68726792233005) (lf 675618015336906766) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 79791760605864921497911300) (lf 878296496611885096) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1062952877763674276) (lf 6715398561528040243240) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15973728398) (lf 1130533261190987832) (lf 15973728398) (lf 15973728398)) (node (lf 974935) (lf 6125057705276382412822) (lf 974935) (lf 974935))) (node (node (lf 11745353871) (lf 109960827043856) (lf 11745353871) (lf 11745353871)) (node (lf 65424767508503) (lf 7527136368864564609070) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827037) (lf 1130538761970434152) (lf 1827037) (lf 1827037)) (node (lf 3260681) (lf 90165859713060) (lf 3260681) (lf 3260681))) (node (node (lf 12416360585) (lf 100066161770526) (lf 12416360585) (lf 12416360585)) (node (lf 8389140541) (lf 1130534357481406472) (lf 8389140541) (lf 8389140541)) (node (lf 1990891) (lf 74772696842248) (lf 1990891) (lf 1990891)) (node (lf 3211601) (lf 9076843020541638803512) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1335435) (lf 11544059948) (lf 1335435) (lf 1335435)) (node (lf 2751766537) (lf 8264898036627138740254) (lf 2751766537) (lf 2751766537)) (node (lf 48933703852101) (lf 882795697320525860) (lf 48933703852101) (lf 48933703852101)) (node (lf 9298226494919463764140) (lf 8560117990604973473806) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7379454313395251101828) (lf 810742501865848876) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1071961176664227982) (lf 7527091329569755938856) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309182611) (lf 1062957274601717828) (lf 16309182611) (lf 16309182611)) (node (lf 7986815033) (lf 9076626829067826954262) (lf 7986815033) (lf 7986815033))) (node (node (lf 79724123619464) (lf 6420223621556246741008) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076653869361651826838) (lf 8265096207105371308084) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321749) (lf 140754334679156) (lf 6510321749) (lf 6510321749)) (node (lf 3490079) (lf 1153055656032239652) (lf 3490079) (lf 3490079))) (node (node (lf 8191210140077751713934) (lf 117659019165736) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228309039) (lf 828747552983023628) (lf 4228309039) (lf 4228309039)) (node (lf 6778560549) (lf 6051198665889813790732) (lf 6778560549) (lf 6778560549)) (node (lf 3375457) (lf 140750642348100) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9463472261) (lf 13423108168) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160357) (lf 8264925058224903012382) (lf 128105521160357) (lf 128105521160357)) (node (lf 127556839309448) (lf 140754334023716) (lf 127556839309448) (lf 127556839309448)) (node (lf 17181802728) (lf 1107963581578280974) (lf 17181802728) (lf 17181802728))) (node (node (lf 95117487743109) (lf 954870335466537012) (lf 95117487743109) (lf 95117487743109)) (node (lf 12282405043) (lf 9298113868637915480104) (lf 12282405043) (lf 12282405043)) (node (lf 1098995421161226388) (lf 130852286480454) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1711436585126035516) (lf 9003056025554968707094) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 12147925125) (lf 7084333429808762830864) (lf 12147925125) (lf 12147925125)) (node (lf 12416639157) (lf 7822338331533634011208) (lf 12416639157) (lf 12416639157)) (node (lf 6510338079) (lf 9076437670186895654920) (lf 6510338079) (lf 6510338079)) (node (lf 3211569) (lf 1062940778773020710) (lf 3211569) (lf 3211569))) (node (node (lf 29140078370853) (lf 109962840309806) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575609) (lf 1107970729880502284) (lf 12953575609) (lf 12953575609)) (node (lf 7047274535) (lf 7231952416195958210572) (lf 7047274535) (lf 7047274535)) (node (lf 3244397) (lf 135247849717830) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1543626759) (lf 16912449603) (lf 1543626759) (lf 1543626759)) (node (lf 15771984011) (lf 8265042151815214858270) (lf 15771984011) (lf 15771984011)) (node (lf 130305886871749) (lf 1098969578946330662) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104664576213) (lf 9002758786880050085908) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9961376916589078724614) (lf 963880282359513160) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 103916265447589) (lf 8265006130714777223212) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108007568553951382) (lf 138005219033168) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3162371) (lf 828752496758816804) (lf 3162371) (lf 3162371))) (node (node (lf 12282159239) (lf 8264961079325340647440) (lf 12282159239) (lf 12282159239)) (node (lf 1548443) (lf 1130494775062216712) (lf 1548443) (lf 1548443)) (node (lf 17248821469) (lf 8707610875103090622472) (lf 17248821469) (lf 17248821469)) (node (lf 3547567) (lf 101160975908920) (lf 3547567) (lf 3547567))) (node (node (lf 8412526037914533249156) (lf 112162400469046) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 42336097181701) (lf 140754333843470) (lf 42336097181701) (lf 42336097181701)) (node (lf 13282128667113555558440) (lf 76971720179724) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3473789) (lf 17180590160) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 286731) (lf 819744752043212816) (lf 286731) (lf 286731)) (node (lf 1384489) (lf 117661971955796) (lf 1384489) (lf 1384489)) (node (lf 12027736550504384708614) (lf 137998776188950) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726061) (lf 7231862345302922264590) (lf 15906726061) (lf 15906726061))) (node (node (lf 9731907719) (lf 864783498371137576) (lf 9731907719) (lf 9731907719)) (node (lf 1062952877763625100) (lf 7822203205952626606120) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53331750395921) (lf 1107986673805738040) (lf 53331750395921) (lf 53331750395921)) (node (lf 135805995245751) (lf 738672807629848598) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 44531361898509) (lf 123154966773776) (lf 44531361898509) (lf 44531361898509)) (node (lf 93696104703966975552176150) (lf 7527172397661583638574) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810587) (lf 1099008061853302892) (lf 1810587) (lf 1810587)) (node (lf 3244301) (lf 1098968476817162276) (lf 3244301) (lf 3244301))) (node (node (lf 1302683) (lf 116558836432926) (lf 1302683) (lf 1302683)) (node (lf 12953559221) (lf 1130538755527983112) (lf 12953559221) (lf 12953559221)) (node (lf 1990819) (lf 1044909887320621064) (lf 1990819) (lf 1990819)) (node (lf 3424597) (lf 1153056756886061112) (lf 3424597) (lf 3424597)))) (node (node (node (lf 7158066364012550996100) (lf 11677491246) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 7084324430306089467934) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933166948361) (lf 90170356006948) (lf 48933166948361) (lf 48933166948361)) (node (lf 1958123) (lf 1153022669206519822) (lf 1958123) (lf 1958123))) (node (node (lf 9597722763) (lf 918828892922937388) (lf 9597722763) (lf 9597722763)) (node (lf 4362461225) (lf 7527136365566029725736) (lf 4362461225) (lf 4362461225)) (node (lf 64327403610133) (lf 1107993270875504708) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852466233) (lf 9076680872263355498518) (lf 7852466233) (lf 7852466233))) (node (node (lf 10134659219) (lf 7527028265980833103888) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813353) (lf 7527136373262611120182) (lf 31339772813353) (lf 31339772813353)) (node (lf 8389369941) (lf 6789032397843495747592) (lf 8389369941) (lf 8389369941)) (node (lf 3227941) (lf 828753596807315494) (lf 3227941) (lf 3227941))) (node (node (lf 1581201) (lf 98967589650476) (lf 1581201) (lf 1581201)) (node (lf 516143) (lf 85221546967052) (lf 516143) (lf 516143)) (node (lf 15638241445) (lf 6789077436038792790028) (lf 15638241445) (lf 15638241445)) (node (lf 3490145) (lf 1098986069003272260) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10000375941) (lf 13691805772) (lf 10000375941) (lf 10000375941)) (node (lf 1044936279962468516) (lf 8264952079822667284510) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15772262603) (lf 1130511269750145062) (lf 15772262603) (lf 15772262603)) (node (lf 16443662515) (lf 1153052356020912142) (lf 16443662515) (lf 16443662515))) (node (node (lf 774698310208405636) (lf 963877534855512118) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16308953267) (lf 7527055302971760164908) (lf 16308953267) (lf 16308953267)) (node (lf 65426915254343) (lf 135250333057094) (lf 65426915254343) (lf 65426915254343)) (node (lf 9445872513900345131196) (lf 6789149506826970382372) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1237015) (lf 9297942718657935556624) (lf 1237015) (lf 1237015)) (node (lf 106115288703145) (lf 9298113886230101524552) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101321431) (lf 6789140484234552836104) (lf 15101321431) (lf 15101321431)) (node (lf 3424567) (lf 9003056034351061729318) (lf 3424567) (lf 3424567))) (node (node (lf 99517413531813) (lf 123156980039726) (lf 99517413531813) (lf 99517413531813)) (node (lf 17248559293) (lf 698140415144149006) (lf 17248559293) (lf 17248559293)) (node (lf 7986798663) (lf 9002839847275296391180) (lf 7986798663) (lf 7986798663)) (node (lf 3309935) (lf 130849266401350) (lf 3309935) (lf 3309935)))) (node (node (node (lf 4764917767) (lf 774708756708950046) (lf 4764917767) (lf 4764917767)) (node (lf 7315234859) (lf 8265096195010743402526) (lf 7315234859) (lf 7315234859)) (node (lf 1062970472097464516) (lf 140754334040102) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104664461493) (lf 9002839851673342902292) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 96216999387275) (lf 963886879429279828) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702859460773) (lf 7822338316140471222316) (lf 134702859460773) (lf 134702859460773)) (node (lf 53332287348809) (lf 129752774836312) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227907) (lf 9002839860469435924516) (lf 3227907) (lf 3227907))) (node (node (lf 100615985488007) (lf 7527172381168909221904) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564827) (lf 1130511267736879112) (lf 1564827) (lf 1564827)) (node (lf 827459) (lf 828737103596027912) (lf 827459) (lf 827459)) (node (lf 3293509) (lf 101160975990840) (lf 3293509) (lf 3293509))) (node (node (lf 88858040197222780681601030) (lf 138550679928886) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681115941660810297348) (lf 882790749048438804) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241449) (lf 1107962482066587660) (lf 15638241449) (lf 15638241449)) (node (lf 3383707) (lf 1108015258624950352) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 900827137522073616) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 138552827412566) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259987013) (lf 1071941933532561430) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676909) (lf 8560027918612425900046) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731907717) (lf 900827139132686376) (lf 9731907717) (lf 9731907717)) (node (lf 7449468943) (lf 6715425583125804515368) (lf 7449468943) (lf 7449468943)) (node (lf 1513262256791027728) (lf 107762541969476) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 135805928128694) (lf 747680007421476886) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1140957193) (lf 6420178585559972954128) (lf 1140957193) (lf 1140957193)) (node (lf 135802102669463) (lf 9298122879135705120814) (lf 135802102669463) (lf 135802102669463)) (node (lf 1826971) (lf 1130538762238869612) (lf 1826971) (lf 1826971)) (node (lf 3195157) (lf 1062939679261392932) (lf 3195157) (lf 3195157))) (node (node (lf 10551816850382935736334) (lf 94569274638376) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 16980091061) (lf 1130481581190922252) (lf 16980091061) (lf 16980091061)) (node (lf 7852597349) (lf 1044909887320686600) (lf 7852597349) (lf 7852597349)) (node (lf 3211609) (lf 1062957271447289924) (lf 3211609) (lf 3211609)))) (node (node (node (lf 2483101701) (lf 12080144436) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999369) (lf 7895981169550786134046) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874249) (lf 1130531060825522212) (lf 57729796874249) (lf 57729796874249)) (node (lf 1958063) (lf 1044913185855422478) (lf 1958063) (lf 1958063))) (node (node (lf 13624270987) (lf 810743601377476654) (lf 13624270987) (lf 13624270987)) (node (lf 3020234769) (lf 7822320299542938452008) (lf 3020234769) (lf 3020234769)) (node (lf 134704470319301) (lf 10402529350) (lf 134704470319301) (lf 134704470319301)) (node (lf 1693418338057388088) (lf 82469278318614) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 7748434236364146507923) (lf 6420241635954756255760) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825655849) (lf 8265105215404137693238) (lf 3825655849) (lf 3825655849)) (node (lf 16980386013) (lf 8559919828922833928200) (lf 16980386013) (lf 16980386013)) (node (lf 3162407) (lf 9076626837863919976486) (lf 3162407) (lf 3162407))) (node (node (lf 303139) (lf 112161729380396) (lf 303139) (lf 303139)) (node (lf 12953575583) (lf 85221547114508) (lf 12953575583) (lf 12953575583)) (node (lf 16443547845) (lf 6789140486433576091660) (lf 16443547845) (lf 16443547845)) (node (lf 3195235) (lf 9003056050843736145988) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13221666949) (lf 14362001443) (lf 13221666949) (lf 13221666949)) (node (lf 1044936279962452104) (lf 8264961087021922041886) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15772246155) (lf 137999850012710) (lf 15772246155) (lf 15772246155)) (node (lf 9224480056519836713138) (lf 6789140490831622602772) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 918828891447050372) (lf 1008911880586788928) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339638579237) (lf 7379508371979579588652) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038939215151174) (lf 10402594896) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 210014640652382) (lf 747687704002871332) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10256777044239291965458) (lf 7822230214356251344912) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 864792845495992488) (lf 698134917183275016) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1826975) (lf 8707601867903835865096) (lf 1826975) (lf 1826975)) (node (lf 3359035) (lf 1153055656166457382) (lf 3359035) (lf 3359035))) (node (node (lf 125906229469349) (lf 109963242962996) (lf 125906229469349) (lf 125906229469349)) (node (lf 581699) (lf 1130511268139532302) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 882782498684698636) (lf 16577798375) (lf 16577798375)) (node (lf 3424633) (lf 1099005860212703302) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11208302727) (lf 918821190502998046) (lf 11208302727) (lf 11208302727)) (node (lf 59926403915789) (lf 6641602578033813061672) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854107422429315212) (lf 138001057890360) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135041812513980596) (lf 1044916484390305812) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10671497359) (lf 1135030264486920288) (lf 10671497359) (lf 10671497359)) (node (lf 9002857885867424759956) (lf 7822230230848925761582) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510288981) (lf 138005084799064) (lf 6510288981) (lf 6510288981)) (node (lf 3350935) (lf 882795692287361060) (lf 3350935) (lf 3350935))) (node (node (lf 1237141) (lf 9298059812248247402512) (lf 1237141) (lf 1237141)) (node (lf 2056371) (lf 137997836746760) (lf 2056371) (lf 2056371)) (node (lf 1892581) (lf 9076626821371245559816) (lf 1892581) (lf 1892581)) (node (lf 3227975) (lf 1098979471933440056) (lf 3227975) (lf 3227975))) (node (node (lf 100617059377319) (lf 117660629778496) (lf 100617059377319) (lf 100617059377319)) (node (lf 117111478853765) (lf 1044920335634071572) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449976939) (lf 1107962482066653196) (lf 7449976939) (lf 7449976939)) (node (lf 3539327) (lf 1108013059601662040) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1204359) (lf 10940039198) (lf 1204359) (lf 1204359)) (node (lf 31338833174537) (lf 6641584558137745408030) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120453641) (lf 747687708499165220) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104127590605) (lf 1153012773601722382) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11342585993) (lf 1008898686447255592) (lf 11342585993) (lf 11342585993)) (node (lf 855780147877691534) (lf 7822230227550390878248) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309199059) (lf 107762542116932) (lf 16309199059) (lf 16309199059)) (node (lf 7986913385) (lf 828744800177422358) (lf 7986913385) (lf 7986913385))) (node (node (lf 79724190736521) (lf 7526983229984559317008) (lf 79724190736521) (lf 79724190736521)) (node (lf 7010591510958326464662) (lf 7822284277342989189172) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056395) (lf 1108016360619688046) (lf 2056395) (lf 2056395)) (node (lf 3277079) (lf 9003056033251550101540) (lf 3277079) (lf 3277079))) (node (node (lf 86441664369572064459407374) (lf 105564391079976) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592311) (lf 738675560435449868) (lf 4362592311) (lf 4362592311)) (node (lf 7315693637) (lf 6051171644292049518604) (lf 7315693637) (lf 7315693637)) (node (lf 3473755) (lf 107758045757508) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630618117) (lf 12885426211) (lf 4630618117) (lf 4630618117)) (node (lf 101716168335497) (lf 7379481342685233922078) (lf 101716168335497) (lf 101716168335497)) (node (lf 128106595131529) (lf 1130534359360454692) (lf 128106595131529) (lf 128106595131529)) (node (lf 17248919785) (lf 1044913185855504398) (lf 17248919785) (lf 17248919785))) (node (node (lf 81000834017446539126980612) (lf 963877534318641198) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1369119578441187344) (lf 7896125290236420390952) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 134704470204565) (lf 127553751547974) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056427) (lf 1062931982679998486) (lf 2056427) (lf 2056427))) (node (node (lf 1243039680132456452) (lf 7379472327789397770256) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 4362543145) (lf 7896125303430559924288) (lf 4362543145) (lf 4362543145)) (node (lf 1135030266232471756) (lf 6789041405042750504968) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3309863) (lf 1044926379994955814) (lf 3309863) (lf 3309863))) (node (node (lf 1368227) (lf 138550008840236) (lf 1368227) (lf 1368227)) (node (lf 864796144030826654) (lf 1130533258238197772) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1892455) (lf 8560027917512914272268) (lf 1892455) (lf 1892455)) (node (lf 3211625) (lf 5906235462) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1006706695) (lf 15033720928) (lf 1006706695) (lf 1006706695)) (node (lf 11611234443) (lf 7896071241543333707806) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162573) (lf 1130531060959739942) (lf 59928820162573) (lf 59928820162573)) (node (lf 8389566549) (lf 8560027921910960783380) (lf 8389566549) (lf 8389566549))) (node (node (lf 17043571204103) (lf 918844286085726280) (lf 17043571204103) (lf 17043571204103)) (node (lf 101716973740197) (lf 7896026213243641315372) (lf 101716973740197) (lf 101716973740197)) (node (lf 122060220809366) (lf 129752774836304) (lf 122060220809366) (lf 122060220809366)) (node (lf 17249050849) (lf 9076545771971115532324) (lf 17249050849) (lf 17249050849))) (node (node (lf 12282159251) (lf 7379517363785671557136) (lf 12282159251) (lf 12282159251)) (node (lf 11584834534455200006170) (lf 698140414741495816) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1585320401457348688) (lf 7231871349203642138632) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3375425) (lf 8707746009480191049784) (lf 3375425) (lf 3375425))) (node (node (lf 125905692565637) (lf 123157382692916) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663171) (lf 85221681332238) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 76971720097804) (lf 16577781927) (lf 16577781927)) (node (lf 3375485) (lf 129749620555856) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1122313) (lf 963877533244899358) (lf 1122313) (lf 1122313)) (node (lf 103915460010125) (lf 7527046293573482151976) (lf 103915460010125) (lf 103915460010125)) (node (lf 15973728458) (lf 138001058037816) (lf 15973728458) (lf 15973728458)) (node (lf 1135041811574325428) (lf 1098959680724205588) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 11745222795) (lf 95667175669776) (lf 11745222795) (lf 11745222795)) (node (lf 1499191) (lf 7379517380278345973806) (lf 1499191) (lf 1499191)) (node (lf 778333) (lf 1130533264412213352) (lf 778333) (lf 778333)) (node (lf 3383707) (lf 1044925280483328036) (lf 3383707) (lf 3383707))) (node (node (lf 1515671) (lf 92369580261406) (lf 1515671) (lf 1515671)) (node (lf 9224227824150015983770) (lf 1130531058946473992) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925351) (lf 882780299661443080) (lf 1925351) (lf 1925351)) (node (lf 3375433) (lf 1071957873766629432) (lf 3375433) (lf 3375433))) (node (node (lf 127005875314855) (lf 116561655005256) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670172896167502018) (lf 1130534358286712852) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1941613) (lf 6051198666989325418510) (lf 1941613) (lf 1941613)) (node (lf 878288798419763216) (lf 140753863868504) (lf 878288798419763216) (lf 878288798419763216)))))) (node (node (node (node (node (lf 90119) (lf 783715955024183312) (lf 1153056760375722092) (lf 90119)) (node (lf 8486285992611741450374) (lf 117661435084876) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027664485213765386246) (lf 828747553654112278) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 13429720636300764741676) (lf 9076473702282449567758) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 9740205152082650513412) (lf 783718705078321192) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1062944631225090188) (lf 7084333443002902364200) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130856783528078) (lf 1071957876786708536) (lf 130856783528078) (lf 130856783528078)) (node (lf 974903) (lf 6789140491931134230550) (lf 974903) (lf 974903))) (node (node (lf 6420178585566483398790) (lf 112159850332176) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 65424633159703) (lf 7822284274044454305838) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810643) (lf 140754334580840) (lf 1810643) (lf 1810643)) (node (lf 3293449) (lf 1044925280483409956) (lf 3293449) (lf 3293449))) (node (node (lf 1515657) (lf 105563719991326) (lf 1515657) (lf 1515657)) (node (lf 4094074925) (lf 1098963530357309448) (lf 4094074925) (lf 4094074925)) (node (lf 1925315) (lf 1044909887320539144) (lf 1925315) (lf 1925315)) (node (lf 3244369) (lf 9076861034940148318264) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597579) (lf 11543273516) (lf 1597579) (lf 1597579)) (node (lf 7046766629) (lf 9297915704756752678942) (lf 7046766629) (lf 7046766629)) (node (lf 57729796874309) (lf 1130511269615927332) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 8781478919489890746382) (lf 1957999) (lf 1957999))) (node (node (lf 1138699) (lf 819749701120606252) (lf 1138699) (lf 1138699)) (node (lf 3154485289) (lf 7822239234749645635624) (lf 3154485289) (lf 3154485289)) (node (lf 1744981) (lf 1130533261996294212) (lf 1744981) (lf 1744981)) (node (lf 7986683961) (lf 882787995034877974) (lf 7986683961) (lf 7986683961))) (node (node (lf 1204243) (lf 6715371526736136437776) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 8265105214304626065460) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321741) (lf 140754334695542) (lf 6510321741) (lf 6510321741)) (node (lf 3522847) (lf 7231952430489609371686) (lf 3522847) (lf 3522847))) (node (node (lf 1302673) (lf 123156577386536) (lf 1302673) (lf 1302673)) (node (lf 4228309023) (lf 1130504670935449612) (lf 4228309023) (lf 4228309023)) (node (lf 15906709733) (lf 6789068428839538032652) (lf 15906709733) (lf 15906709733)) (node (lf 3408225) (lf 1044942872669519940) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10000343173) (lf 13422362691) (lf 10000343173) (lf 10000343173)) (node (lf 128104447385737) (lf 9297942726354516951070) (lf 128104447385737) (lf 128104447385737)) (node (lf 15570903176) (lf 828753601303609382) (lf 15570903176) (lf 15570903176)) (node (lf 7986913395) (lf 9076842997451894620174) (lf 7986913395) (lf 7986913395))) (node (node (lf 112709673787525) (lf 1135014320561684532) (lf 112709673787525) (lf 112709673787525)) (node (lf 12148170899) (lf 9298167911833444024360) (lf 12148170899) (lf 12148170899)) (node (lf 9003002017000365523092) (lf 138004682096710) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304224719085) (lf 9076843001849941131286) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14295408773) (lf 7379481334988652527632) (lf 14295408773) (lf 14295408773)) (node (lf 106115288719529) (lf 7896125307828606435400) (lf 106115288719529) (lf 106115288719529)) (node (lf 778327) (lf 1152999579059339272) (lf 778327) (lf 778327)) (node (lf 3244337) (lf 1098969576328855590) (lf 3244337) (lf 3244337))) (node (node (lf 88253503491431971867082756) (lf 112161863598126) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197744825) (lf 1130538755796418572) (lf 141300197744825) (lf 141300197744825)) (node (lf 7986864231) (lf 828739302619283468) (lf 7986864231) (lf 7986864231)) (node (lf 3309933) (lf 17180524614) (lf 3309933) (lf 3309933)))) (node (node (node (lf 2617368583) (lf 16913031292) (lf 2617368583) (lf 2617368583)) (node (lf 8633859947400709554314) (lf 8265060166213724373022) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 112713566560397) (lf 1130537658029604902) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104664576181) (lf 828743700665794580) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9961448974183116652550) (lf 963880284506996808) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101716973625493) (lf 7527172396562072010796) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348821) (lf 17181925456) (lf 53332287348821) (lf 53332287348821)) (node (lf 3187075) (lf 828752497295687716) (lf 3187075) (lf 3187075))) (node (node (lf 14429642887) (lf 7822284257551779889168) (lf 14429642887) (lf 14429642887)) (node (lf 2056381) (lf 828747552714588168) (lf 2056381) (lf 2056381)) (node (lf 140752589668572) (lf 9002758780282980319240) (lf 140752589668572) (lf 140752589668572)) (node (lf 3178821) (lf 1044936275599605816) (lf 3178821) (lf 3178821))) (node (node (lf 8412526040113556504708) (lf 116560447045686) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943860034904130) (lf 1130493676355878932) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638257865) (lf 1044912086343876620) (lf 15638257865) (lf 15638257865)) (node (lf 3506557) (lf 1062977062656868432) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 77978150488493595035746308) (lf 819734301515366416) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 123159530176596) (lf 2751782949) (lf 2751782949)) (node (lf 1646665) (lf 137998776336406) (lf 1646665) (lf 1646665)) (node (lf 130307900154029) (lf 738668408912248846) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 110510650499207) (lf 878307491728326696) (lf 110510650499207) (lf 110510650499207)) (node (lf 1433647) (lf 7895990182247599030312) (lf 1433647) (lf 1433647)) (node (lf 53331750363153) (lf 1130538758749208632) (lf 53331750363153) (lf 53331750363153)) (node (lf 135805189939383) (lf 738672808166719510) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1140973577) (lf 138548129792016) (lf 1140973577) (lf 1140973577)) (node (lf 93696104730989123407757334) (lf 7822320302841473335342) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827027) (lf 1130537662727225452) (lf 1827027) (lf 1827027)) (node (lf 3162383) (lf 1107975676206120996) (lf 3162383) (lf 3162383))) (node (node (lf 1269907) (lf 117658348077086) (lf 1269907) (lf 1269907)) (node (lf 12953559213) (lf 140747891343368) (lf 12953559213) (lf 12953559213)) (node (lf 8929278100447367282850) (lf 1098953083654373384) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408215) (lf 107757508804676) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1089541) (lf 13087653934) (lf 1089541) (lf 1089541)) (node (lf 3825541129) (lf 7379472335485979164702) (lf 3825541129) (lf 3825541129)) (node (lf 57729259970569) (lf 137999715794980) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943791) (lf 882783597659455502) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476770955) (lf 918841537910636588) (lf 11476770955) (lf 11476770955)) (node (lf 3154452497) (lf 7822284270745919422504) (lf 3154452497) (lf 3154452497)) (node (lf 64327135043605) (lf 1130538759554515012) (lf 64327135043605) (lf 64327135043605)) (node (lf 7047159865) (lf 82468741365782) (lf 7047159865) (lf 7047159865))) (node (node (lf 12013707411) (lf 7822176171160722800656) (lf 12013707411) (lf 12013707411)) (node (lf 3825655861) (lf 7822284278442500816950) (lf 3825655861) (lf 3825655861)) (node (lf 8389369933) (lf 630578719320277000) (lf 8389369933) (lf 8389369933)) (node (lf 3260709) (lf 8560118003799113007142) (lf 3260709) (lf 3260709))) (node (node (lf 1843345) (lf 100067101294636) (lf 1843345) (lf 1843345)) (node (lf 516127) (lf 137998105100300) (lf 516127) (lf 516127)) (node (lf 16443613413) (lf 675616915288408076) (lf 16443613413) (lf 16443613413)) (node (lf 3514795) (lf 1107993268392230980) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074117765) (lf 14228414548) (lf 11074117765) (lf 11074117765)) (node (lf 1044928033423917192) (lf 9297969747952281223198) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13758980235) (lf 91269867552806) (lf 13758980235) (lf 13758980235)) (node (lf 16577880275) (lf 6051207677487115059220) (lf 16577880275) (lf 16577880275))) (node (node (lf 918813498284261508) (lf 918839888039215168) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16308920467) (lf 7822203208151649861676) (lf 16308920467) (lf 16308920467)) (node (lf 48934106488855) (lf 138005219033158) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445872513900345000124) (lf 7231871364596804927524) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 47832447049751) (lf 7084360451406527102992) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526453) (lf 9298113888429124780108) (lf 12953526453) (lf 12953526453)) (node (lf 1843423) (lf 738665111048454152) (lf 1843423) (lf 1843423)) (node (lf 3506487) (lf 9076843010646034153510) (lf 3506487) (lf 3506487))) (node (node (lf 95119098552453) (lf 138550143057966) (lf 95119098552453) (lf 95119098552453)) (node (lf 17248559289) (lf 747682759824424974) (lf 17248559289) (lf 17248559289)) (node (lf 7986798631) (lf 1153022669072302092) (lf 7986798631) (lf 7986798631)) (node (lf 3342703) (lf 134148203937862) (lf 3342703) (lf 3342703)))) (node (node (node (lf 4765048839) (lf 878297595452440606) (lf 4765048839) (lf 4765048839)) (node (lf 3020201997) (lf 9298113863140357341214) (lf 3020201997) (lf 3020201997)) (node (lf 990904631520952460) (lf 882806692436803640) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104664330421) (lf 9076626827968315326484) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 9731956875) (lf 963886881576763476) (lf 9731956875) (lf 9731956875)) (node (lf 134702322458773) (lf 7896125292435443646508) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288983) (lf 138004547862616) (lf 6510288983) (lf 6510288983)) (node (lf 3260675) (lf 9076626836764408348708) (lf 3260675) (lf 3260675))) (node (node (lf 118209782210711) (lf 7822320286348798918672) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056383) (lf 85221278531592) (lf 2056383) (lf 2056383)) (node (lf 876647) (lf 828737104132898824) (lf 876647) (lf 876647)) (node (lf 3342661) (lf 1044936275599687736) (lf 3342661) (lf 3342661))) (node (node (lf 88859811084653856798556166) (lf 109964048269376) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111747322053) (lf 1130511268542185492) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108474212521) (lf 140746884251660) (lf 128108474212521) (lf 128108474212521)) (node (lf 3408255) (lf 1108019656671526992) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1335429) (lf 918841536031588368) (lf 1335429) (lf 1335429)) (node (lf 3825541159) (lf 138553498501216) (lf 3825541159) (lf 3825541159)) (node (lf 40136939708425) (lf 1130534358420930582) (lf 40136939708425) (lf 40136939708425)) (node (lf 16980484301) (lf 8781388847497343172622) (lf 16980484301) (lf 16980484301))) (node (node (lf 110510650499205) (lf 918841537642201128) (lf 110510650499205) (lf 110510650499205)) (node (lf 96218744414351) (lf 7084360464600666636328) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 138001863196740) (lf 1728595) (lf 1728595)) (node (lf 1112522164304265398) (lf 8560036930209727168534) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 44531361882121) (lf 6641539514444890226704) (lf 44531361882121) (lf 44531361882121)) (node (lf 135801968418983) (lf 9298167915131978907694) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728715) (lf 140754334613612) (lf 1728715) (lf 1728715)) (node (lf 3277077) (lf 1098968476817227812) (lf 3277077) (lf 3277077))) (node (node (lf 10551960965571011592206) (lf 95668786282536) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16980091053) (lf 698139315498287116) (lf 16980091053) (lf 16980091053)) (node (lf 7047258181) (lf 140746615881736) (lf 7047258181) (lf 7047258181)) (node (lf 3277145) (lf 1098986069003124804) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4630585349) (lf 13087703092) (lf 4630585349) (lf 4630585349)) (node (lf 101716168335525) (lf 9297933719155262193694) (lf 101716168335525) (lf 101716168335525)) (node (lf 57730333745161) (lf 1062939682415673380) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040960233) (lf 1107963581578133518) (lf 16040960233) (lf 16040960233))) (node (node (lf 7453250302387237781643) (lf 819750800632234030) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362444817) (lf 7896107275837910876200) (lf 4362444817) (lf 4362444817)) (node (lf 117112149942421) (lf 16844980294) (lf 117112149942421) (lf 117112149942421)) (node (lf 1693417238545760312) (lf 1107967979624726550) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1220629) (lf 6641602564839673528336) (lf 1220629) (lf 1220629)) (node (lf 35737953542185) (lf 7527172407557188288576) (lf 35737953542185) (lf 35737953542185)) (node (lf 14832804045) (lf 9002641686692668473352) (lf 14832804045) (lf 14832804045)) (node (lf 3211559) (lf 1153022670817132582) (lf 3211559) (lf 3211559))) (node (node (lf 319523) (lf 116559775957036) (lf 319523) (lf 319523)) (node (lf 12819292335) (lf 1044920335097200652) (lf 12819292335) (lf 12819292335)) (node (lf 16443547813) (lf 738667309400621068) (lf 16443547813) (lf 16443547813)) (node (lf 3260771) (lf 9076843027138708570180) (lf 3260771) (lf 3260771)))) (node (node (node (lf 13221798021) (lf 14362632278) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 7379562407478526738462) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 91269867700262) (lf 1679437) (lf 1679437)) (node (lf 2007157) (lf 738671707447132180) (lf 2007157) (lf 2007157))) (node (node (lf 918828891648401540) (lf 1008913531800387648) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 31339638464533) (lf 7527082324569524437036) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151126) (lf 16845045840) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 210014640521278) (lf 8560036937906308562980) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10256777044238822162438) (lf 8264952072126085890064) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 516157) (lf 1130480481410842632) (lf 516157) (lf 516157)) (node (lf 1843297) (lf 9002749773083725561864) (lf 1843297) (lf 1843297)) (node (lf 3391803) (lf 882806686732550200) (lf 3391803) (lf 3391803))) (node (node (lf 125905424130181) (lf 112162266251316) (lf 125905424130181) (lf 125905424130181)) (node (lf 614467) (lf 85221681184782) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 8560172032700990390284) (lf 15638257831) (lf 15638257831)) (node (lf 3449251) (lf 1108013059601662022) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10134610055) (lf 918841536971112478) (lf 10134610055) (lf 10134610055)) (node (lf 90673421238057828838834188) (lf 6715389554328785485864) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1062970472097415308) (lf 101165472284728) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1135041812513849524) (lf 81369766690836) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 11745239183) (lf 86871082516496) (lf 11745239183) (lf 11745239183)) (node (lf 9002839869819446395028) (lf 8264952088618760306734) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973385289) (lf 138005219033176) (lf 5973385289) (lf 5973385289)) (node (lf 3416479) (lf 882795692824231972) (lf 3416479) (lf 3416479))) (node (node (lf 10134659209) (lf 7896125277042280857616) (lf 10134659209) (lf 10134659209)) (node (lf 1400987) (lf 85221278679048) (lf 1400987) (lf 1400987)) (node (lf 1990885) (lf 1153022668803866632) (lf 1990885) (lf 1990885)) (node (lf 3260743) (lf 1107986671322398776) (lf 3260743) (lf 3260743))) (node (node (lf 96218610196615) (lf 123158187999296) (lf 96218610196615) (lf 96218610196615)) (node (lf 125907571875973) (lf 1130531059751780372) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040960235) (lf 140746884317196) (lf 16040960235) (lf 16040960235)) (node (lf 10939924496) (lf 1099008059235991640) (lf 10939924496) (lf 10939924496))))) (node (node (node (node (lf 1335431) (lf 10603749406) (lf 1335431) (lf 1335431)) (node (lf 57728185999399) (lf 6715371534432717832222) (lf 57728185999399) (lf 57728185999399)) (node (lf 57730333745223) (lf 1130494776941264932) (lf 57730333745223) (lf 57730333745223)) (node (lf 139104127590573) (lf 7231952417295469838350) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13490069641) (lf 1008913530189774888) (lf 13490069641) (lf 13490069641)) (node (lf 1071961176664260774) (lf 8264952085320225423400) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14295916691) (lf 138001863344196) (lf 14295916691) (lf 14295916691)) (node (lf 7986913369) (lf 828744800714293270) (lf 7986913369) (lf 7986913369))) (node (node (lf 9731956877) (lf 7822131135164449013776) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651925158) (lf 8265006135112823734324) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1663131) (lf 1130538762373087342) (lf 1663131) (lf 1663131)) (node (lf 3359007) (lf 9076843009546522525732) (lf 3359007) (lf 3359007))) (node (node (lf 10671546511) (lf 109962437656616) (lf 10671546511) (lf 10671546511)) (node (lf 4362592303) (lf 1130493675819008012) (lf 4362592303) (lf 4362592303)) (node (lf 7315693605) (lf 639588118269378572) (lf 7315693605) (lf 7315693605)) (node (lf 3490139) (lf 1044942872669454404) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483200005) (lf 12886237248) (lf 2483200005) (lf 2483200005)) (node (lf 128105521160359) (lf 7527055295275178770462) (lf 128105521160359) (lf 128105521160359)) (node (lf 15570903236) (lf 1130537657895387172) (lf 15570903236) (lf 15570903236)) (node (lf 15973843176) (lf 1107963581578215438) (lf 15973843176) (lf 15973843176))) (node (node (lf 95117487743115) (lf 1008913530592428078) (lf 95117487743115) (lf 95117487743115)) (node (lf 1369129474180055056) (lf 9298077839840896450600) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 1098999269653364932) (lf 138004279394374) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2072701) (lf 1098960780235833366) (lf 2072701) (lf 2072701))) (node (node (lf 12147925139) (lf 7527046280379342618640) (lf 12147925139) (lf 12147925139)) (node (lf 11511056563710617616424) (lf 7896161332227578953792) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1826911) (lf 639585918575034376) (lf 1826911) (lf 1826911)) (node (lf 3326247) (lf 1107976775717666854) (lf 3326247) (lf 3326247))) (node (node (lf 1400995) (lf 98967723868206) (lf 1400995) (lf 1400995)) (node (lf 1581121) (lf 1071941932861472780) (lf 1581121) (lf 1581121)) (node (lf 7449944167) (lf 9076536751577721241612) (lf 7449944167) (lf 7449944167)) (node (lf 3309929) (lf 127550328799302) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1543577607) (lf 15033172035) (lf 1543577607) (lf 1543577607)) (node (lf 15772000427) (lf 8265006123018195828766) (lf 15772000427) (lf 15772000427)) (node (lf 59928551661581) (lf 1062940781927301158) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389566517) (lf 1153011674492731412) (lf 8389566517) (lf 8389566517))) (node (node (lf 25840603766799) (lf 918844288233209928) (lf 25840603766799) (lf 25840603766799)) (node (lf 99517816152213) (lf 8264961094718503436332) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568553951382) (lf 138004547862608) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249050817) (lf 1153012775078117412) (lf 17249050817) (lf 17249050817))) (node (node (lf 14429642899) (lf 7527091316375616405520) (lf 14429642899) (lf 14429642899)) (node (lf 1564861) (lf 738675560167014408) (lf 1564861) (lf 1564861)) (node (lf 1585320401457315920) (lf 747672310303211528) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408193) (lf 9002893914660080746552) (lf 3408193) (lf 3408193))) (node (node (lf 6641602578041397330052) (lf 138550545711156) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1728707) (lf 1044920335231418382) (lf 1728707) (lf 1728707)) (node (lf 1108016365787996326) (lf 1044912086343794700) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3391869) (lf 130849266401360) (lf 3391869) (lf 3391869)))) (node (node (node (lf 22541129293831) (lf 1134993975838007326) (lf 22541129293831) (lf 22541129293831)) (node (lf 130304812884133) (lf 7822194198753371848744) (lf 130304812884133) (lf 130304812884133)) (node (lf 14899822734) (lf 1044936279022436408) (lf 14899822734) (lf 14899822734)) (node (lf 2023543) (lf 9003056024455457079316) (lf 2023543) (lf 2023543))) (node (node (lf 96217938911367) (lf 98965710602256) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339772796951) (lf 7896026214343152943150) (lf 31339772796951) (lf 31339772796951)) (node (lf 761939) (lf 1071984265065775208) (lf 761939) (lf 761939)) (node (lf 3178761) (lf 1062939679261245476) (lf 3178761) (lf 3178761))) (node (node (lf 12416376969) (lf 94568603549726) (lf 12416376969) (lf 12416376969)) (node (lf 1548349) (lf 1062934733338279944) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 8560172030501967134728) (lf 1990887) (lf 1990887)) (node (lf 3457353) (lf 1098979471933505592) (lf 3457353) (lf 3457353))) (node (node (lf 100617059360903) (lf 117661166649416) (lf 100617059360903) (lf 100617059360903)) (node (lf 7822338331541218279556) (lf 1130537656821645332) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 68726792478797) (lf 6789068429939049660430) (lf 68726792478797) (lf 68726792478797)) (node (lf 756694357259911184) (lf 9076861061328427384936) (lf 756694357259911184) (lf 756694357259911184)))))))
set_option maxRecDepth 524288 in
private def p31683 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19e28b2c20d22ca45ae10c8ed2a2d31dcc867516780c64544041516580c60f540de85d72102082474682fd06263c3c88e84d30ee21ddc3ec87cb0dfe1c74041800502ad434e0db80610117173c8694089811200040455163862608228b0c6490d8e19ca788c63d1e21457e34b831b1d1945760c18e58a2b7098c1be51598c921a4286ad0d51e0d455e0db85d103e1452e2eb9080a18706dc18090c30111435677c80631e0a452c77291571da606f42eb823f04120c4c86a5157a2a63be28a5c06307aa1a9c35680891e1e3c3438487070baa19243ad87a30ef61cf48aa8ed322ae0c6c8a58e8ca2af0f5434b903909963c2c2e4840aa2ab0f540db85d103e2102c17e84cb0d2d435678790d52299454e031808922a31c248a7c75b0ef6433a8a6c3d50b9a1334205514b899e101a8a4d133010d451e3ec91458dfe021a8a1c75b0ef545063d1873ca27f09d43b3513da19a42843dd513b806605d472c5139852607ba89bc5850ce544d61e985a109520fb2899c70922631d6c3bd90cca25f0f5420342978212043c70890df05360a5c87c846b08ce0a1423e838f0a9e06ca271c3d50eee101a270c4e10a1e138a896c49b09bd44ae32485b50b1d44a60c08e58a24f12ac1f65125a23e055a3d9c3db0f65448e01b8086a243013486f415387aa102c0a9911f85f61dda88ec5cd09a6102a88dc7bf2233021c192c7a30e0d0c8e19183690649445e022811d01a144562d485f2a2270194054800ea22319cc16486768e271f4c389510f836e08740f790c1010d44362e2806b03e1442e0db8129060207c4884c157220f1cec17dc7cb0e390bde17d836105ed44160c58543075e1b5c80a8198a207154426d510182c6154c26f50ff8376013c0ef467d889611fa33bc67d0aee19da5a0c65f0cc22d0287ec48508fa02d408350fb8b72079a25bc4b70a4143e605680cca1ef192433a50f58c9216d433a50f3876e0c72877d0ef21ea43cc7ed50f5a1de3dba879c6ad1fd143c605d8a088f831d6c3e042758fb21dc486641c9836a00ec13a81c8a1df43bc7f086ab1ed943be35786a91ee943b63249038a1d702b408340d1815a034234cc6b90dc51a5634a857f0d3143a60de820b8bba082a873c3b320ad43961ed85310a6610123acc7f506ba1d943ac430b86161f5e3f8874d8fae1d32871c285051a097406750e18d261a4418d84dca1bf02b406750dd8322033a86dc49d0ca943660df825d0059435e86690d5a15e0222858c0632161434e18181f0a1a3007c2c750cf8ba243361ea84089ff73fec35586a91f013fee7c486af1ff5432e1ea806f08154326162837ca18f1a8434f8f78a18b06f42ed858ea18707c4860c7630dfd42fe2a7847ea17b01c484c49598232046c69c4955a17a256432e8954a17b197c330897aa1770214395c72b0fb61c023a3c7d30e8d42e62f281ef216f1d8c3dd50b58fb21d0a859d0a10f0542c61ea8409010a42be3b887d90dfd1fae3f587ed0f1142b621a90ab88362dc2854c25b0539429e32e8bfea14b12c43f1878d8fae1e323efc00f0e521f6437246f78fbe1bdc3d3855a8fab1f8c35986f98df21f52360c5290d81428e1e983eaa1431f643b8509f86062a8a84ec1b50391192e35d864aa1370f4c2cb842707d5192e3258520a133096c059810681af19bc36740d381a6004c06b50978a6e0fbc23750958cd619942c746d58d0a1b52849c38b0c0a1b12848c7ad0f5e1d82391c4d70f221c8a368c53b0da1423e35c86cf0da219242d7858ea11b06ec02485b705d2090c0f2508b80aa0ffa375c00f0dd61ba2844c55d210f1b64842d0130f49420e2d583fca10306f4188823f041112e62cc81c8896b12d425c8520a0ff155c0d9507d81660a5c083507b859a0df283cc53708e541de83b8f430d4e3d3a83bc6af0d4a3d2283ac2c5063d3fae7f58f6d1ede1a8c7bb4feba0ea3f6c3538feaa0eb1abc3528fe28ea341a43a84e259c4a390c3528e229c4b1a9c3518e248ea71f2c3a9507387b606ec02b802ca0e30b84176837ca0df14dc29047158fb61c52836c38d036541ae2dc805708011db63d1876ca0d31f6c39547338c921a5a097c12f06f91bd637a8732816f064405b5047893605ca3cbc7cb0f2d1c7e823871ea0cf14cc832c44b08dd416682c871ea0c7189c15146fd8e3e1bf4830c7a50ab9417e2ee8208a0bb06f4105505b820a0a8a82cc7ed0f49051e0a081470059415e12d82a2a0ab14dc2605053a0921572828c76b0e1b1f4c38647178f961c5a3e2c7d30f89413e3248672a09b1ae4368504b8fb61da23a0c7e10e81412680d87a6a08f1fb43ee47938f5e1e4a3c8c6f90f2141163b687a30e61410e1c79032a0831da43ed87bc96070e8c1d68b02a07f197c1c486c2a07b096c14f503b8aea1a4a81cc5d90d2540de80987dca06b06fc0e0837ca067096c1445031889e1482817c6b9072e188c369502da0420f0a815c1cd07260a0a814c3dd07be1482813c2c5204540961c28a02a047096c1c9837ca043406c3af47b38b6a100a3b1c7d90e691bee37d87628dcf1b9c3d98572a03f04b4016501d8936130a80dc7e10fbd40663ae90178fda1c7a80ac7f30e4b1ebc39250138fda1faa808c3930509403e2b987bb0fb21eca806c7eb0fda1d72805c18b0a8a0e840cc4561889a11b22afc56109fa157a804c45108f9) (ReplayFast.packedGroup 6 0x165c8935161899e2ada784c3d51e11457e011814a897715540d944b7897612da1f6c3d307d907c60db81f08f9b06dc2e287cca2a30e541be51398b8644ca105c07b037a0c6c105510b8b5e4582782c5c321993b96324869280ff01fc78286af1dc9422607e802c9e1f06f431a82069e13133c2054f07836e44e277cc0b10a413bd62cb85bf0bc93b4e08a80848813102477c4e8d8b8644f26a7c6490b6a45b23b8c5dd22c510266a7806300fe108c2e183d50ee2102272cc649185b177434847c986261a523e0c7090f8217923e1c7c10e111dc603f84230b8608cc3bc87710f461f643df86ff010e02248a88f090b26179239ac7350fb21ed637f80808c5718ac2b987c90fb61ed23aac06b22151cce29b84c28e3b150c84444858fb61f0a240c4810a22121203fcef907aa01fc78387551e0a108420987331a9e3bd47698249185a01bc2e885d502fe06147878e8d1cb21334094830702ae1c743e5877708194576073870f8fb21c3a8a7c2730b3a117c0d1512980c604a486a5109a1020af286ac30709a644248ab47559df201fc7828ee50eaa3b4c2108d4f2252435285ac1b7216944a610b85d100de133c88591288f9f18ac39f875b0f9d451e05380e68eab3c14399c07f1e0e10842098d4f185e3bd2382c7ed0eaa0d721f5c71d0f961c1203fc07f07d6061c3995113825212ac020813a8e671ccc03f4f0d87260be2708c54f0acd1cce1f5817d0e663b4c1f5805b1d1a353c77c85d107aa3c14267840b0ee21f6437f81831cb200cc10c80868e670fac02d807b00f238446a78ef9021e3a346a78f05099e4574019873287d73be41f5807500e6016c76985d11dca3a341ea91468e671ccc0414db98ad24332399c7090eb61dec89743eb9a9e3be402d83eb00f63b4c0ba8ee5043a3964203c03322ed0fae6a78ee51df2016c74684071e0a133c39983eb1da51cce1ea873287d70fac6a744079d1a3b9402d8ef91a9e3c14267822f07aa101a399c21d0ba236e437943eb80f20faa203c089080e1c22379c30122ad173e03585cf2215132604e895c898b131428384c8824f01bc093420980de453c045407f9e0e01fc6a7818704111ba62ea873281c7174403781b707aa02a414891130de61bc4374875b0f461f6c3bd873d0e22102c0f9814f01c5100e1ed84029b73450420542099df208246dc8f0d087a457a8b5c0e70e261dd2786cf0d1dc936e66dc90d48413082486a51698a2e144426d42099dca3be41ea806d04123b4c2e8914786023c14267840b0ef21e8c39e821722ad44ee87983b706e20a72104cef91b7201b41ea81bd0bae30bc1048ef505fa44ec78251438b1e098c31782a29b7301b477283d5041a090476981b70ba20c046dc81f08ed31da43ed806f22d144ee2678719225143560bd8e8ca16b07bc15f9081a16a1cd2786d13b1e0a3c3c35685d5222a3c326dcc73f0eb61dec20584cf1e0930be2eb8241185b10f48b74719808212ac09483ed02ae1d9c3ec871880ff3c1c03f90d48f9b0c040f8456d8a2e136a14bc3db00a245fa03fcef900fe0834031822f0432043c7728ed31c2206f42eb820906261f347874127a29a4504045407f9df2018c03f85910ad201f408781151c2236e40568f05052e3b948bd8ed3037a175c11f9081040e049c2f94297821201fc77c810f1c2204546dc8f05015a018c2c8856900fa1a9c78785d522f23b4c0de856d040e08242f9831b024f110474683db00a2133c14b802d0326049c0a9456d8bae3c140318591185e30b42f891431dea00dc2d0856d010d3c462258482811706dc04541a38bea181a03fc1a300fe45aa785c12902ad01fe2eb81bd03460834104807f045e043c7728e1106263c3c77c87cd8bae06f4106820705363c2c2e3828f1e22460478487790bea1f320d1c1a31df144ee3538f0487d7043c70841a380c60fac78781a31da64474746913b228d44761ea8307223a455c8a0d1410ef1451e1f58f0f00c6451c8c041a387d63c3c0de8063021230bc616810f022a38446dc80ad23021dc43ec86ff230600bc01b80331dea39641ed9173005a11a423381310a42068c14b90eaa307018c04351818b9a43328bfc46b0801454608a8db9006e00cc77a8e5908d645ca1f5cf111df20fac76980611e0a4544030917f1dca060c04380331cb145fe030917ea2fb15442905179a2fa45e28bfc08722fb00148be913b1d1945f60308301099e055c271c71d0f96138a8bdd179006645728a7d14f0e7d45e60309177a19e451e8a3877087d73be40de8f090baa0f5403183eb040e082417e831b1d1a45dc04380051e0a133c0ab871d0f961ddc20585c9021e3c2c14d8e10a2ef0a3c384875b0f9e043c708829b1e1617d42e4862aa2eb17248665173809a042408790df1c210fae03183d5021230bc616810f022a38446dc80ad1e0a17b42f891431dea00dc04387010fb61da41f583ed08ae12ac72c9165809a033a8a1c0ad037a0f6c0288401080600b42348467093e4592203d143080d45962908551034643ac0fa8694a26344c439f515f9dea16747888f08a2ab018c8a64317862e0c641be47078ad242c22b6cf0d0c9215b42b487090e0e1d6c3d1877b0e7a102c8aa84cb099e457c76950d59e0e459486a5171837a08228b7c5ab0be51f3631587a30f99459677c822f22ca3b928b6c4bd05d6)) (q (ReplayFast.packedGroup 6 0x36962678daa985f3a3c6178e8692e3061c4b84d9d9d0a019c7458e91043643824b8c5cf01ca05ec0c0812312e238046fe8e0b1c2a382470991071c1d2a8e267875492e312045518e871dc639547738ecd0ba2133c094897102a6037c31a8b10954736740328da51da23b5c7298ed5099e170c094912f12e21ddc17d8f0b05fa054c06f86351545369603283011b4a46dc10f8efd1cba433c2678db58eee0bec7854da58602464c77e86af1df536767478c2f8d5e3a425a3c30123252cee05880ce95472bf40a78b108fa712ac8ce45cf80fe1f84072804500fe06040c387d30b56100c2e7840092e7090403a80a48f4717548ac45cf8a6e01fc3e991ab02f646a4240910f098630bc8d991af0f4610644b98e571da2173c78147a39cb63c643d18efa8f9b06f42ed9171005a0b2c09a46eda1723ba410d8ecc81cb03940bd807f0fc21bb46ce8e0d1c02384c22d8e0f099e2d1c0c08dfd09562d2c29b84c10a2e11ba376c1810f9a01fc07287e102f612043e8910f098241945518efb1dee36ec7478e5b07aa01a401e810d0152116c09488db0dd92a8e0c381811b4a019455184cf168e467c59d8dab822625c259dc4cf225e1ddc17d8181013a06b455b8b3b06623c2c31d8e5e95473bcc6db8aa31cad36966d58e891c9e2a8e22d84ab16891f3603f817b01ca1f8455180650902044c3e68efb1dee3c4c6dd803d2312170c89f47cd8fc22a8c8de84cf12e2027404681af0f9a176c7874aa39b563a447458e890b8601a401e913f231125ce26784d11e05204e3c3876a89930c0410f84c915450396072804b1c261c9c8d68e14901f174410b87548e4f061c3578e0a8a071c9c28140e5809646b4025818101ca1f44887854f0cfa10041ff85b5098503960c0880f02f601fc24091bd0f9a01d42ed91b900d20f54089881312e225cc07284cf1e2636ec72d85c3015204a401c917b219903960348e9101ca3c123e6c1870302369408680a90f9a02746da8e851dae3b54766823122c136d603490cf0eea1c4c14880e69b4b36ac6de8db31b4a36d46dd9107843e0c0426791068f9b25c44b987cd1d0a133c76a47cd80d2433c3bd873f01ca133c77387cd1e2503963ba871300d236ac74780a9099a441407251bd830e46ee77e8efb0d5e3b8a8dcc09d1e1d1bb63768787092546de7738f13043e3b528dac4bd0f6546ce8d591a3083246c610b8ed4901f203c02591ad8b5610048d68402a35f174c8ac47a39daa04a43d151ad8a6e1204225863708e546ae77184191dcd46a674784191d15469e22780b6a34b30a46158520901f1f4c03f46f1836e203c0f886f10e7936e66dc90a2a3473b4410b8ee2a34341048ca50b7a16e46528cfcee108b636d28ced1950b2e01043de919ba0960fb28ccc4570925465e03382910b8a07ba8cac5970bc9464e8679191a282455a8c4c45b213544ae8c78e1321c23b52893c06921c1430e86190cea23b16c4200510f8a1e145c23f50e1a19e174414890c28fa71f4c77d841b1e25435603490c7a19e1744148821721871dec39f81eea17308c410b8ed68fdb176c10347e18fc23bec2088ef68fc3109420c8ef28fa314143e847db8a9e19f23ecc717001d1f4e21884191df91f46284847e81c7042c07147cb8bba43820a9c06d02a51ee6030910e8f6f087486147af8b8a42e23d6c59323111e8e03790d48f430f6c895479f80de4472379c06f0de51e7634e90c6897306d425c40d78d72035a36ac5470da906560c581948337062c0cd41c7836a071a0e5c1b503950f9e1e983e687d30f4c1f4419d831606720ccc18b0331065e0c5819683e706dc0f941ed836e07b2205c3d5081507be0db81ee881b0f5420647658856449a393c7650e4d1d2e3d7874a8eb71ebc3d647098eb61c22378c7a30de11de63d187788f031f443c0477f8fa21dfa3a4c7e10e910d763f0835c8eaf1fb43ab46ef8f961bba3c3c7d30f0d0b0e3ed82c28e171f6c38546e58fb21b922b9c7b90ae51e6e3db85728a071e8428147998f3a140a3abc7990a051d2e3cf85028e931e6c281435d8eae0d72161c74905851bbe3a582c2801f1bbc00746ed8dda003a372c6e5001d1bc6378800ea2eb01a48ba515780de455a8aac42122a943ee0dd90faa1b71aec86d41c98b3e0722867c06f219d1b4635c86d0a1170f6c845508387b6420a83ec07920f904d60c781348cab1aec32a4267837e099a103c1bd040d08160de820483cf06ec0f341e5837607920f0c1bb03c1078e0dd81e2840706f410143ff87b60ffa202c3db080917ee35e85fa8d9f1ae436746cd8d721b32365c6b90d950b460e082d083bf06ec0ef41a5831a0692369c6b90da510061ed840087fb0f6c1fe505f80f6417a8a5c07b229541ae1ed906aa05f14ec817518f80d201bc704518d86e20dac18f510d805a1604103428d8936136a143c28706c60a320a8c6350c7d03860708150a20f01ac0db8f0b220e4432893c041224d42e610d90b8852f16c414b5027876e409a8c5c075047a1dc239fc75b0e7d462611885e48f9b087c3e651878a0e136a8c2c44b08e5460e2ec8690a17306dc14990b8a2ff42dc2f251318b8644c203fc07f030e102282fc1bd0636417a89ed13d0bc945ee3758772a2f3145c2725173837a0c4c2ee8204a2db15548b1c44b08f91dc60de87708f171f843c5512787a6) (ReplayFast.packedGroup 6 0x48c7258065036a070c01c8dfb050e00ec13780a903023a04094809d030e3e1c11182d711061f7a38bc06f0ba23c1a0a9c4ab07d9038e76b85e4807305ec7ec8ec901c6392c01c8dfb008a3fe4270871702a63d4c03a8973014a3ffc11e8e1682a701942e8872f0ef61cfc0a9472f82763fb238bcec9099e392c032840f0e5e3ffc2e1840b0ef61cfc38b8f530436393a38bcfed0e5e103c76484cf1c96044c31f863101461c5a397c40f1d92133c72580651fda044c897877b09021cfc2e981531ea6090438bc0750902081c0c0828f0f99054e4098e1281c700e46fd80451d923fe403880e3014a103c38b8f5300d63f6426785d108161dcc3bd904b0e7e204c7c381851d0204a40a9819321d60a3c0f7820f100a3c8c7ff908d087a40146de8fb88e2f3f6403880e30e32400c01c8dfb008a02942078ec91ff23454689806d099e17242058773209613247ff843d22563ee479185a50086428c22b90de8993178431f40e39ff2384c1068ec90d5e3ffc80382411ea601ac18080e30e7a1de431d90030b963fb47ec813b899e106420540e3a2ae3f6201ccec91ff200e472589312276038c09d82430472091c7c38f5306463ffc26484311fd904ee071913b041a02e47918287007609bc49e89771f72384c025818106523c8c740812905ae24dc0e382f70e5e16d438b8403094e04ea822c5a5213a41141f6513b80e202e4052804b00923ee4791828704de25dc53d82231c2525de2128fec92633f647fc8ec90146038c26784e1126225dc4028ffe92ef02e421e8fb91fda11c422d8976900b08c41138f871e464234378c6a92009038e08c8fec80731bc47648ff903023a04094803903023a0470980930146026c207810b0152019468a8d13100a3c8c3578fff22563f640718f52a257175c2d69113a2e2081c0f2902703c541462dc81e48de31bc48284ef786d60a22378c18700723b24094810b015201947fc8f87100a3c8c02486f1014a01d47ec8f53042e3bda378cf871d92083411c82471ea60c8c7ff83010b8a1bc2402c0390172070c0da822304de0b5c14388050fbf1f7c0e350d58b72078a832c129015200e41ea917b1e111f6602083d302521f64889476989561da41f6505183023a0277bc5d1030e05ec0c08f871d922a8c7404e5d82f63b2270ccff9030e385e3578f869c2b171477b4e13830e3e1a23bc5c5044207ba238c4710a1211da707c5d100de0a4c86143e980820fa2706c61b0c7d382e832844b0a0a11f26d5c5c3083643343ba90a10f0e1eec6d54e01853637f62ed905c8e330a6c3f640e5a3423a1a06dce5d1c1e397406d80e5081e028c70987191c2e17240bd8e0100da133c784877705f601d40c081871bfa382c78582fd060a45c42ee8e188e33384c05183d500ea103c2ed917105fa06040bd8dfd1c0201b42678f0b05f61ddc78485690b861c6470a843d1c193c260368f089e071e942ad4e5d81b6397412080750bae1c9c10347cd80d244bc40c8775221e1c4c8a387cc9e0300f422d8db89dc7156c3a487a69b73124c3c28783209642846dc4e5d80fe044c72e4e9180d245d414a916a9cbb3b8c78991bd01ca01a406d84810bb601d420780a3030205ec8b88e5d1d220bf42678db5225d3b8e072843f090246f406d85db00d2039420785c3219a1dd4389804b07b601d4051818102f6081c14780e7014e443c3e64ee1858a0bc2768c5dd040d3b3e3f786d89d13098c2c740eb8a1e145c24140e981d6001c0744e5b826a00b272ad0a11d11382628a851f08fd12f625e84049b3b15540d249718bf202bc13340db81b6384c06d817b1c0238240728e0f0ba2463c20784cf08161dec39f8f031027085c37941f38926204c74340e18b3a02a401e8273017a414485140db9e020394207807f013e061c0bd81811b3a10f472d897101b6394c76a8ecf022612ac267913a81b70394207817b1cb6061c03f897107aa3c040c08d9d087a027c2e890cf03e6449c3b987750eee1dec3c382fb0e7e03842678e5501b644fa72ac2171ca9396e0728187081e468c7718ed09b3b027c20786ed2376367489584cf022624c20f9d0d51dc1038603381b7030e05ec0c08ee71d1e396c1808129008207cc07086eaa27f01fc24a84ef09ea44ee4bc87d1221e130206dc5d107aa019c0db812900821bac06d8152a23f116484d51079026124a1f4c4ab07d1431e225846ca1731f447084f0f8b621012781c1871c153c0605180e49dc7019c77190e11df53b8e8938ee30d5a1a9c7808f0f1e0542de29884c09e1f3bcc2404f0380ce43847814ef7a16e465a779c64923053b5e3dd8e8ba142433a744c7bb23293a1e01e91889d0b16841f64e5f83e245042054dab8926179422b8daa9caf15541dc81a49c9f0a440f74da5809630be2d584008e4f18d424045cf8baa17ca072c5cf01ca01140bd8727185e38047098e0f099e01b40c08123030e37f44b98e0b1c120c042e88f0b223e102a617c7270b9e0394022817b00fe048c0c38973185e25c47278da523623b9a727cda5225536f60209134985f01fc7718e8b1da20c04089829112ba44ec4a3497180d23a1c8638e848e4f25c470a87271c2525c64b880750b9e0394022817b00fe048c0c380a5041a46ec0348c2f1b4a3c4c2e18113219a1dd485087870f76124c8ca85e508ae3bdc6d5c5910801))) (q (q (ReplayFast.packedGroup 6 0x3d4c2b484cf037a01e411d823f1d923c8c7c3803b006a072c6fd82d7015a014480f8e80a293046c04251459fda103c8d580391b3244ce08d80889fff01dc09690729d0b19e433982c522a1397e01c8d991f7200dc0988277081e119c8d58e4b1fda3f6408d808521621c042b485d1209641a48518f5308ae116c11d823f1bf63c8c7c380ad213a384c1348e81009a0352234c03b022a42ea233c03908ce3662098c0391b3204c4233c0631fb104c67ec80391b323a1401780371f7200cc74080311bf6060c72f8f2304ee392c00580391a2a344c1298079015a0f6c0dd802d02620504803846908ce11ec2904e85807236647ff84230b8644cc742512780f23802742d1ab0072021c6cc4e5f807236647ff8fd90846170c03180351cbd1bc601a81152176435a203c5990bc909de20380391b3209dc79180350016392c38c8f5300c246ac8a286f11fb1397e8d591488de31bc4203c039080e366213bc0391b3209dc203d1271fb109de7ec80391b3209dc74080330016392c38c8f5300c246ac8bb42bf895e3a1213bc4071ffe002c15f80391b32392c38c8f5300c246ac0298277235a04b437886ff2336021a70bc4cb05fa397a378c00b1c961c6470b4407880e3a0489e86f0880f002c72587191ea600e46cc80612356101a838c013016641c40f2519b806e00c47dc8dfb015a41ca15fce4b00ee3f6401c8d99057e3ffc21191ad00161c647a9919b0072366421191ab00c20b9c2038e80a33700e46cc8e4b1fb20afc7ff84230022002c38c8f5300c246ac0f285910b7216dc7dc8443200a00dc54c80870e0219848cd51ad8016392c38c8f531d9246ac5a38f86857f002c72587191ea63f642e880771d9200e46cc80610ba616b415f8f870be6103c7f6811b0f6d0afe72580771d92002c38c8f531fb200e46cc806123563fb408d82bea357392c005820d0e3246ac7a9471980f21c628d5c039043236628d4c7090111468e2258400a3430b5c0e34d118b7234428cfc05304ed466611d81e48c9b0df432682d0a31f16e402b9112a2c30d14190515d80f60c448b8513d80a616dc17781e4a27701441ff50d78b3200ea803c5b900ae1012725ce4b0016435c7ff863b200d0afe01c8d99083a0afc04286ff214244bc2678ff8a1af00e46cc810f046600e46cc805d1fb2108c2e190d6a257170c21180350b321f02801c26706f917e62fc82669e0f16642df87cd00753b5e08a80889a23015c20147c18f820212005c00b0c7d1ed63df8325011115ae2cb913c801700e46cc800b02363fb2005cfd92276400c7ec8ed70016383c7a9400b8ad63ee48018fd90b9200e46cc800b1dae345468980790f6a3c8c01a90b08f6b015c1e0474180aa46d22b5d0031fb2172401c8d991dae00dc85843c1847644aa16ac45701a90b0e2e58f068157047c87c400ba006392c00590a101563f62005c00b1f0e0afc01c8d99021e017476b87b4857f00e46cc802f006a00cc7918e8104ef09142d680e985ce0792005c0391b32043c76b90030016000c7fc80e90dfe02242198fec81d300e46cc810f052a01748ae40aba27645d2006c2d9231d002e8018d111dae0a5401c8d99021e458402e91990e021bfc38187470e1e03a4073800d001602ac83482bd057e0e0c1e0854b0dae1fbc3f9874106ba1c9413b82d50332072c17f856b0585458601c8d99021e400c14a805d1dae00c40549161233300e40408d98a32f1694851518f8b46072a8c4c417219945f62e48031022e42c28bdc14905e9451e22685faa27f0b141904ed78072366476b91471ffe45f48bd8dfb009e44fa8bec40f041a00e46cc8219044a3d4c79185d70b5a17ca8bdd1471ffe00bc01c8d99043208bc11281151ea63e1c791914b00ae3b247dc805f01061c0c3c38fed0072366408a845b092545ae3bc90cca2c3457437f5147807208cc6cc4e919d22433276bc0391b323b5c89fc2251e4544ee01c8d99224f10747f64ed7807236648938f871dae08647a95127807208bc6cc4ed7a0063fb410680391b323454689811b04663ffc2d6912b03ca016c03c82e71fb2392c740841d006645d4748d0af0105397620d85e49c33428c82085e49c2f3a2c7a9403b807609bc84e4e1380820b5c0e54dbd899610324bbc06b060207c2441c5b703c9201616283b706411f7e28284de8ed30e4c81941c382924072047c15f026900e60e18f2300723fe47ec89771ffe107c3b4808f041a08e44418f528ed3048c01c408f8fbe070c79180490ed207941c9808e8ed325dc0e18f230b6e1da2047c7df20660a247fc8fd912ee3ffc20f808f03863c8c02480391c263d4c6de88049c270dac1b880750406081c1a283210b02057486c4dbd84360a4454449779fb23fe44bb84191fd925de01c880503863c8c12385ad011e3f6401c8109024637ec0548e912006174c2f947df811e3f640e18f23009200e40848ff90242048c7258fed1bf601a420c87df1ffe091c498c5ad03c51f7e2e190cd1e021dd47dc8787233241aa3b4cfff0de31bc47fc408f9fb21f7c01c80a1011e103c0e18f2300923454689843f225616b47a981e50ed23e1c10b8883a24e20123b4c7df1f72103c0e18f231ff2423417390051d0216840208768900b048472547df887a38647ff47cda0d21ef42f241c3807204840e18e5c8e5f126c8be41c38072) (ReplayFast.packedGroup 6 0x312c5f48c6508be12bc5764a7da47a29f291bc273188e31bc10c9236a49309cc117925c984309cc0eb836506ee0a2428f818f0a1a0644610822f2492496c839847524bb29f431d845f1961496e31d8c42a4933084050823b045e045492487030f0e01fc614845d083a124a610d25b047608fc610525b83ae174c08a827301420d941bb8289040e4974317925a81c3117c070525d8e3201f41b283770512147c2868473024a01fc22e893ea4b71c642e98019031e064483985ad218a49545e88c6f08be038492cc40f0be549561b9851b0ee2495292bc3730a362e745db8ba50b5a175c3b892568f8f1f1c3b690a2a4af163c92ac1e10ca9494e08c8b72a4a341a43a2524f823604545d8524d9752167491e90a2a497151490a5249822a00bc28f85150a1a146c04080632349491e02f8f0aa48b025449f523788be29f291ac2bd210207ba8b5c435193122be22f89b48f9f1f3c0f7458980c6021413ac7c32329028605081d78a3e145423e41c9839248d45dd41c984de09cc61b40a19c1245ac1b28377051248dc28f850d08e6028410681c91742083c10d8b9d12622eda0e4c18f032209cc457923d08ba41cc629820f00fd02860c78191014209cc457923d08ba0f6c8398c53196a00b403f85d100de15ec0e484010e52103c13a40a1831e06440c69245173a09c4457923d07b600b42c6857b0b06162444084010c6a075c0508106a48b2eb45d8818f032206340dd9073005a2ea491e8411112e237c31a85f1020e028422152438af200b2920c3a1078522be0c78191115a22bc016523da47a117422c8ba8a47b2ec422f8c98a47748ec107822516c548ee60e821916bd45ae1b283770512063c0c8916b005a2eec0dd8c3704de20928b5c36506ee0a2491b8bbb0a3e14341ed8475194a45ac91d8c36a2d7317c66085d107b6329401e857903c608348b58cfb048e2dfc08a8417216145ae1068c5f198201bc2e883db194a10542cb916b0ba21efc72e8cdca46f147c0c7850d032206f401683db0af211d491b8bbb194a330401e923d186e078c106823904762dfc67d8115085e48fe2e190b0a47b0f6c652923b84de22bc91cc45b19b948de286851f07b611d491c92368f9b089c3e684b8a473143428f83db08ea09c44579239175211645d8523987b648e291bc57907b648dc13988af2473117c22e8c98a46f2ea45d68b9d0b3a078c106823904762d545db8037085e018c2e1911b0bc948d61388b9ca46707ec12940d78a720e5406b41e185d20782918c1f50696094a4a4c14906a206220ebc5f1049e06ec01681d70b1d182e30586130b1d251e4a484f3128d48be2d885af097d48b6294902d0d8948ae0df81bd0539158630b853b09360fbc90b84bf0ac24252914c49b0981489e177920ca44b0984151522387b60f7423652218c2218242c7521f8cce19b42c7521d8a863a04842855aa43715fc2ba8678a43307d4879825306e218ec14f4e8187523a0290bc5e7087d48560cd9213a0b2156a908d013202e0ebc8fb819b0c4e036424351798aa245e424351058936154488184dd0cfe0534882520f81e21202906c5b703cd0a961a581fb04950a86152836b054145de31a82a2a127149c8bb9092a417185c2365209a31a0a7a903c65f0cc22d32902c5dd0409480e294903ea403128c09a51ff872241328fec50709bd47ee03c8202a3f305a419051f7875e152c36c51f5827e051401640b788a602da8f9c5b303c547c617586748eb31a1c16087590dad418e06c9062a3df16cc0f051ed83ea0a7a8f5c1e10b6e16cc3694e818a863a028f4c52f2125479e0fb802c8f1b18d407b848289671e3425951e588a603bc05b51e383fe43ca8f0c61523bf18342c751bf8a8e46fa8eec3a30dad476e1c486630d851fae24c84eb0d0a12cc3f586d6a3830e5c8e051d7818a475a8ecc1cd05e1475e05f802ca3ab144423951d38b62100a8e8c1fb0639473e2a58ec8a39b145c23951cb83d20c228e0c535238147262da8400a38f176c10251c5a0261b628e1c49f0269470636e919aa37f1a1436b51bd851246ee14191b98b6607928dbc5fd0d8946d60e691b30d8e0a128d9c1cd05e546c624d84dc8faf1a1c16081eb0dae1f5c18451afa07e27528d6c079005946ae0488254a337186482651778fce1d6c2ac46c19d9219743f7901b0d81454630d80c9051128f61d683af14794526277855ea28b0ebc36b90afa02a066a80fc7ef200b406c81f4ff985f23fb61b882849fb30dac1424fb98a5a19743614f87a06e1b0a359c6b30df21fc2274c3e309d23eba7a9c3b305453c8e34586d69d930ea4740c6870dad1e4e3c987f28fcb16dc0f044638fca1e042314e5f829a19fc1904e4b83ea0a726fdc5ad03c1366603084210ba2021c857840a9a2b169401d44678b5a09de02481e2826301340a5403980ee407a005ce5f0262392c00580391b323454689847b08f209dc0178035006e00cc7918fb91d0216b425b840284ef09dc7ec80391b323fb420e84672356452213bce4b1cbe3f6401c8d991fda1074233813104ee46ac38086ff209641a485090cf219a3d4c2b4823b047e3c8c7c3803b006a003484e81cb1bf6401413482d7015a3a0402691b51f720b5616a90a29cbf119c09882772356392c01c8d99081e397c1ed8fd91ff2451438086ff20d2428486790cd225e)) (q (ReplayFast.packedGroup 6 0x2d8c10d805b16de174491a4bb580f22d8c10d805b16de17440f787390e8e310c5bf8011176a0af2648c31d042e0c045424c65926248ec5394c4384e60af25eec0d91c112ed6134826f23e62d7a407c80f176a493c5aa4bcd899e36625e5c03303062e5a5dac80f022a494a407c05f00e601d40388bcd176a2f7426781870302310c0858bd1179e203c5e54c43974a2e844078b9697bb2eb40858bd6979b2e6c0858bcc976b2ed40858bdc9877170c8ca4c0b97be0a4462d4bc98a3e14545e44bf9831e06441ed804b00592f2631b8482824318d414f405f8a3e145423f805f0322147c28a818d0242041c31a847c9763147c28a812108fd2ea631a8106973b0d441254707810a1c048258707214511a631b8d190f46347202fc00700be11a428f8515171f18dc23e4469976e2dec66c8cbd249e2e3c20e851f031e14340c88469186641cc237844313f511a6031841d006211a25c7c063083a00c40c7819108b632848398c3308d30894383846895db152c8a248af82d206223e0c63d18851d9631e8b8e8e6b021486082c28de3018439a82c2862308bc63f41e1806200dc5d441798b9242c2050c0a1085e45aa050cb73084e2daa02fc05f01422dcc2188b76814310dc21a8cd480bf07841198179249e2ed401880a1247e08cc2f0851f0a2a143428d91a50de23c1c030805d00be33146278bd718161c64700831104a91ba664a857d18490286018924f0466063c0c890730142162691f8c94814300c40508cb50b861622050c0a11d0d15f6031912a83c307845b58b550afa2dca2d1c06f0f5d15f6743845b0232441a2b4c22721ad07865aa8007031e06442b44179800e063c0c8817903c22d545b58569a0e62d7c1138f0704eb2e0c31c8b8e83c3001c35786a90d4609d40c8818f20e608cc2b48bc903c2310a2b4c191031e41cc11986390ad215f40448ed70f8115f62df851f0a2a143428d83250f7e17942cc8b9d00fe45f48d2456984662efc0f08c3a84eb143428d8c6f195232c413a8cac82f3001c1f086af0d521a8c2b4823302f115a6286851b16ce2e1c5c78b8b04eb16bc88586490d8e47c42604179800e1abc13a817920961ef48ca80070d5e09d40bc904b0f7a3bd435186a907c2143428d85c30b8a15a425f85150a36333462786490f9515a600385a30c7215f213ac0370d461aa42cb870120960fb425382750b8615a22d1cd1d1a42442c68c458580c6102a2beced7179105e611980370eca05e45d28e8718ed05e676b8b9702f2021c02f8b9a8ae717dc8624569999a33448858cc887d3018c11480868393087404341c78afa1892050c76f0e123b5a04bc6f50ae5001e050836506ee0a2428f850d000e2eec0e38475194a0fa45bf8049039215a404b8cdd0232116c49f45699982337422d841115cd0fa6003836506ee0a2405081c7194a2eec0178017003204542d18c3700a60fa467d8cc1085e08cc91f43e9994a168c61b85850ad20fa22c2c5ad0a3e0ddc1b6820d043208bc62f8c830bae081c92a858f0bf61c648a143e98b0a1c048258bf9194a33b491c83e88b47089468a8731064a3b5c2b4c42919b9071e5dd802f00ae012c02a81c9186e2dfc5fc8225038e15a42c2c58519d9020602f80808b0b3b5c2198cdc8ad32eec11287010dfe41a4850909d21ae46842b485a319f6320c6868ced1982018c210915514f6102c689834b09961ba20e3c04b16fe045402b8c37044a00bc1fb83f50b0a1c0437f9069214242740e385a305a634346608ced22aa19e43248d128b0b103c044400781420d941bb8289000e2bb4286804b0a3e11d42c28273115e012c1398c99247a04649224aed86ca0ddc14480a103ae001c5768584817b02a408580bc95db2ddc139836506ee0a2428f850d08e62dcc22e8119127e2ec457683e117261122576cb6b07ea2bb40d784f515e12ec6573841916dd2e4e31d8b8e8b0b147c2868b55009601240238475039248f45cb8ba90a1a146c5da84c109562bb2003c007175a001c0eb80a1005e32445c9810f00762edc2e9858518ca10745d84c65805e043c03180850e02412c8349237173a167c6325237805e063c0c89073249916165db80a1002e00641b2837705120db41068219044a08bc5d08b9d24ae081c2d685852285324601787c100762edc5d8841d1922083410c871917413246031808521621c042b485d120d22e8438c823b18cb072484e8b9c8f83046c5d8403b80c6164c11984230b861f02003c03b18ca00ec28f850d08e6001c050836506ee0a2465a827300fa48dc5738c91088548de21a8cbc9923015c6148cbd044a078686b8731064a3b5a01dc51f0a1a11cc003811504e601f4050836506ee0a2401d81e1083a30862238ae68e5b15141d7921483c3018c03e818f03223364119912b084601fc5739073088500ee031811508ba48f466c8057046644ac03f4007822a028401781e10b3e089401d8731064a3084112859f00761cc4192872d0e1a0454139802f0102001c05e8c6588ba32d2610c063010129f653e8cb5086632e253ec41d084233520f0c1d704e602841b283770512147c0c7850d0322078492d907303a6091423a923d15ae0d941b6863b07a22b8419c8c9083c330840eb925b04e6075c050836506ee0a2428f818f0a1a146c0c8907300a616b423a9249246e07842638a7d0432) (ReplayFast.packedGroup 6 0xa5a2c4c0830b111c4600380830022014402787650e22115c063873520961c2c64a8477184a046c2be4765809e004403e80830a3e1454286851b04d2031439a9069097246942b8811b08111cd638987010ee6021408d8f0519691c4e0c8818d00c6018402e8c4f17ae0a6c0834711809e0134028808301a60424388870101111c4604186e920d2412c04180070b2e0fb4253857117e230a415f81cb19920b4c2d780890cf20c9432487bf199a17048ca47038dea12e22d1c7b51de915c6041923e88ef11ac64c41e18106017c70480790e0615c40f08ba1189e318c8be8c5283c3020c02f8e0900f21c0c2b8871300ee016c40785c508ee07840188033175a2e6c3888bbf172e168c3db8595174a353c5e0447780be016c4078083010a1bfc3b184770526017c041807900ee2f32389c05f00b6203c5db8c5b19fe00c439a4711976e2e6c5d08bc508461e7a381c0070c72017c704807700f2016c4078cd10e0600c45db8b9b1742108c2e187b717962e92381c80f00be382403c80070c723344388870322ce316a388c5c30846203c04190b08e17165c85145718ae2108c381c41d19b115c665e8435196911a682986c48153314c1488bda8107001c1068765015211a43e0805f171601e404144698466089461940838152147c28a8083090d02a63b28469041a038c5bd87c1044e2d7a041c5f70eca08341b9851b1716176c188915d0466089465e8bdf182230cc1ea8063021e16cc3e0805f176e00840088031015243140f281e305ce0ba41348bf50caa04a48b9828f01ce1c44389870b0dd61dd438180bd0ae2462404184571942103c835431184660c423b2c637041a1d943e0846901c6252c476822f190d23b6234820d0eca1f04071894b176a23b45bf8a7c976b08bc6394b7f8baa169c92c4a7d8b9211a410687650f82038c4a58a7d0062017c02d880f1d2129f61178ba4929723b44a5820d0b4e1d943e0805f0022079428a851b14fa0d044b1c4dd0d2923b6476894b841a1d943e0863700be147c28a8077090d23b631e876508d208343e080e311da175c5da48ed8eca08343e0805f002224c42d381e5004206ec1b9851b12960ba4476494b86e6146c3b2820d0f82017c00889310b4e008423481bb0c1a163c32a913d031123b632a91de8f83013c476476588d21d9411287c091db16cc14081e288d305ec0c08b7f1776061c1068bd108d210f4476807517d601d408bc19100be045c86e48ed8a2a146c26e8be3042e146c28684c1031e06445f48c57189e23b46254469841a061c5dd8bd10a2a0db41b9851b176225cc052831d00e213745f1821718ae313c2678bcf0b4e08341bb836506da0dcc14e8223183a07940f182f50502195c407896312960c1414a846897c7085c6014bd197c62f444b9807517d7048c02f4bd1988e2ec45e84be398f62fac603818f0a2a143428d8191087a130463784dd18e623b625584cf11de23b4049802c97a3301c03581b718f62fac28a851b014a01c45e884dd18e6133c2e88be3052e31dc5d2841920c92f8e63d8beb0a1a146c2608c6f0956104c5a54b7f96fe2eee008804500bd2dfe5dd818718fe08345bf821718b52eee0c3820d16fe08c410d8c4696ff06f403a8bf900be048c3e4c43f0149045e30d80cc800f001c66e411186ee0d940c880cf01a6013c142400d808a0292003c00d000e2eec08b837706ca0a140918bdc801b32945f18b7f00ba044408b8c37006a089462180850f921c0437f8c8320d242840068d0d198242c48ba912f0b9a34242658ef31a251f266608117186e00d41128ca517c6044402e80850dfe428487090b1225e317c2e684cb0f92344a662c28517b932c62d28043195b42ec84e4ca5822e001c5dd837706ca0a1408f8bdd8a3e14340c880d3019a01442364117800e2eec28f818f0a1a0644027811718be2f746569073194a11b486e8cc10212382408e8b7f006e459a656c51f0a2a11fc0388b7f022e317c6608bdd023608648a94c6581b211fa5eeccc1083233b208bc51f0a2a045c03c847e822f147c28a847f000e2eec0c8804f0a1a147c0c7907308da047c86e400781722f745f18c65195a001c5bf8219022d32b662f807900bd31960038c4316fd045e0038b7f00c200c408b8c650109001e5ee8be30172001a635c2e70985319637f90a1219e3302621c43319d930862a5819a800f01c40034c158b2608842f24a7d94fa075a5e6ccc5182a318c5e68cf0976b08646354b93a0320f0a5c3c18d036529f653e86390a2a14340c685670366017c046812494fb203c02f863700e201e40718b8b088e29f45c3892a971708641198c5a970f017c5c1c08d0f412d761a783d096ab494415e47a181e204923a3c0890f861eb22b4c41d22f9038e407805f00b600441bb836516aa2f745ac807901c61d1c1448b7f04e62e4c5b1837706da2e0c14f829318ca08342b447478eca038a2b4c29322120b0a071c05f17ba2d645b7807916c6174403b8b5d16aa203c00f8b7b043615a41498b8316e6106c3cf80e517162dac2ec87470bee1e845c3859501c51d1e5b78b7b16e6106c5aa851f06ee0d94286828916fe11cc139845d184115a65ac807916f62ed41298b59176a01e45b1821b00b62dbc2e881ef0e721d1c6218b7f0e6e41a42b48b5f0b660044656826906a2079a656cb5900f2)))) (q (q (q (ReplayFast.packedGroup 6 0x344c36287dd0fd21bec4f583c310c221745cd8b7f077626425cbc163172d430672581b2a177406c8db50b188be3d6284dc50523a942261b482f0a0e31af412f837ca0cb15447884cb18a9632c2822cb9b18e5406615889cc9ff701c40524f239322037c4e6415b85920bc2080c15b238503ee08080fa9e0f04240d94f018756066a748c1032111353e0c782c7204503fe07f8d4e9d1307640a282f69c9f0cf47274e5d866627aa72bc3ef24510a2e1c9861503b60a2a72ac67305e9393e1998aaa9c9705845cb4c998a6e326263fc5f118fd38561f784709c270bdc5e284c49c0b12bc8ce4e0187260dc416f828281f703ec0164da586e20d8c1bb8cd89b330dc41b182f29a9f03e40164d2183aa028c12a4d1d827e00b268cc2c90ca9345617982f500a6078a689c52f1411343622885fa9a13096c1c9903d05461da414281bd015a01e408881cd03b2444c811858119ff0b1c0164cf18726408c81a82c90b1d313e29b83ef189e12fa572cae506a233c267dc17d172d33c615a8ab099db145c23e4ce9853e33441514bdd8a1a147c5ee847299bb01442244cd9a06a3a241be4cd587420e7452a4ad185620adc568477180f21dc2668c07922e1333658582af156133260c182f899834264875902a997b0b241be4cb587b610fa658c0df033530de61b82f899530df481a825f0b1d32961ee847c99070e4c6414ca180a2101264ec2b905622a42327c64f0b1d32661f7846c84cf02cc1334c9583b20a1a643c3ef0989320e14282dd85ba0df263fc1f50146094a63dc25f228d31de1ce902c98e71bec1e14c6f8cae1312631c5f10c7d317e1dc837c98b707343e982f0985317c46144c57829e15240cc4c53872607343e982f898970fbc6254c4f8a2e11b2625c1490989311e0ea825498870b140b08320986f0dc41454c338c5a18c42c74c29814630960e68254983b15442414c158726076c608c25b0509302e31786330b1d301e0c890709807104478041d78ba2075a071c23901c51bc610c86f097eb171460a4bf1870a48b20e4c06103910fa621083e88d83150c3604bed8b863972072c42701c92fae2138e14854b0244152408180660202070c10b01c12fa61c991b297c700fc8d0413b80da04ea2bec22d0af92f7e021904482a701040a946ef80ce393a0dcc1b90ddd2eb62a58bac97430ea45d04bdb8a9e3c425ebc54f16dd2f462999184979f010c8cb4bcd8a5a476a15fc041057d2f2e2d6919897933fec34e86a50d463dfa5cbc555172d079e2d981e6897b16d425e4bc580ae4352233c24708cd2f0621e8da4977f015c87d4bbb875e405c809854b175a06645dbc67f029a137a5dac54b0fba405c809819b17630a548fb4bad875e1b5a5d2c1f521e52e862a38f229737152c80b901303320c1436b4b97877604140d24b8f8a86156a5bfcb7f0b1e1aec164902297170b1c3db4b7f83f218cc81e4b7785e218f43e94b7382de395a5b7c5330acd1c8e391819896d70dac5b1c35f05092d7e225853b0c4611ca5acc55b14fb421436b494b876e392a476c16107720c723e9c37106c2073414247b7853e0a8c05691ac8f5f0e4c7f682f28f3f0e147dc47758c360a223b2ce070e6b133470247138c461b42380c6fd0335079e027828103cd0d6e2d78572861f047c890430d861e0d6c18644bd80aa12f216ac53708961cba0ebcf09228225da071c0750bba463a054c18f03220b52041d17f03dd016e03b8172800f016c00381d71791016e054805b16e6075c5ac8b7701c6020c0038b7b08622dbc22380690b860a5c8668e5516d50a6e21587d284eb165c21587ae83af016c05481d716de2ddc03c8b630106001c5b984191c1e09d20ebc05b01522ddc0718083031a1c04875828f16e6075c5b18b6f083207820ebc7010536075a380c05b0152047c07146e986a6092a08bc117197232d42128c94822f045c64e84191931045e209841119a902a65d880071776045c04980830dd2017c407836d00ea0ddc038829d0e261c0460580a9012224aa054c0a9083610c465c471381222492380c6e900be001c31b87008e23061c12646e997761ba2383c17b09bd1ba6374800683c301bc0f047038086169484e47018a3e145403884868dd3064406685898c36033a02dc0070a3e14545c7805a853706440c6829b00f2041a2b8c02121a111de05091190e6107862e890c281431694709405b80fa001c0f0805b081e0a5c050805b03c2001c2078297194210a466c42d58376013c016405b80b607843b28ca1006e020c0038191197a018c16a8c330502013c06a847708ae1c1a16ac0630eca328416a804d17ea11dc2d28063006e020c04287012096054c67442d58eca32842d280370106064423b808519621c04134904b05a911de08d8cd8881346a43b7405d8b8a179202dc1e100fa020c00381d700b600bc01b80350066017408d840908d61ba45f685b30502079c91382e719521aac63744098322035414087351849017603e8007032211dc06a82810811016e03e8083000e0644388805b0ae2042406780cd00ba09a4140876f0e0610222b8c05b0ae232d202ec4570e1611da02dc7110106046c2c48701010a016c031805d0e26047c5eb45898236020c003851f0a2a143428d8191209641a43b285892136115c06a8269050212e42b891a48ecb01f40038735888e) (ReplayFast.packedGroup 6 0xa7c67485d70bba35d491682b5246a2aaa916d22d15bd49a693482a2a4d743e4066801b04c24894934c29d0bb645c2878d0f1137517e605985f88cb3196437352678be2190a932c649207619ca931c79309a949860dd81c105e5397e2a583af1cbd497e35d837c9cbf405c8098e5ea1a30bc42db82f48907112c241862d21a1317e1628c5ea4bb112c831525b85e616cc68a52598a76185c3695257a0262eb258bc145162d478e4e686d1055626ea8d6d18508da46ae02890f8a2eb43ac00890f8a23314dc23650d58aaa3c4226bc689093213ac0a784d6a00705d417844518a3a02d42289002a1a3120c318858f0c16418e2da846c9fb314142604b878a32142c26048d78c3230423b2c1cd06a21eba391c5490e451b465c381cd0eca0e4c868862318221d9486881090da206cc30688d7170e188c1a881cd072645d48b582f1050a3f64065813f06d6418a868c1090eca2e1c1a89118993b43ac00890de970f32743688b870eca042412d861921aa2912861c07100ea0a72744c555205133c60b291e2970f1b4430688d511ae32743b286b92186353c12d810921a23a240d98b8701fe33c415150d1993a430c368825b0eca1ae41c98109170e408c17086190509430e64e86d102124352666c37105c20a1264ec6d1193a3332368c3930eca1b441a681cd19053f660e683930fa60a143d782f104be199c3368181049609542eb857120b9320e36f86191fb20f42522c6b90726320c142850d05d21b4a368c34f0eca1b441c98a2587661b7c1e846db872607648d646d183521b4230fc3930cda187c36646d18da229141578a248da31b4436d4f778a960ebc162831f21ae2a4633f814d21a11b6e3b283930dbe0f441d891aa8da31d9408483a70da22a44658854b0e4a1fcc1c986df0c32441c1e891ff06d614142848687050a0a2436d81d90c4e437c24346d18eca0bf41c981090dbe1864368904d07a21b34282850906d6199c142828903b2437c19a848720721a1c71581131eed1d963b290c307663c8a92ac22f046608647975253842e357291cc68515d9430e7918765078a1d941d890c306d60da41c9810924720734815828505e2186c8b2801b20ba06042eb8254a3572c041578aaaa1871d941b4839321861d941d891ab13d5494630d8640a49f47848efcd0d0b1d46ae4d38765079246ac19a8f36a35707ac4e650c3839a45f412547658eca3c8a5bdc3af0a96430c8fb4b678302095259ac68516691d968ef8765249e08040ff81bd182a21848d586bb0d7a163a188c31116f608c45b3524f8eca06a431a90e701b249326baca2514aa0cd43438d7504663e12926c991075e308439287f3239e27aa924c51b0a2a13728efc7650c6a40f28ccc3af2331435e162831c8ecb435c8ef8b0b055e435c8ef876506a22ac28efc34f0ec916262c48282a257404c5d0510b82f6092a3b2c7651e47435c4fb4b7781f636723b2c39307a22ddc91c81cd03521d9416281fb17d20e4c16282f110c205d40a28149027e0c8486c910b05091d960e6912b04aa175c82e807900f607341c981091e4626444f5924917d20bc48ef81490ce619243b252498022006c1b882c90fa640ac2d380cf0c1e15c2895c109225601d46608f23132227ac0bd876589c2284c0a787651c0549165b4823116f948fe31d8480a3bf0e4c8ef523d8ce60bca5bbc39307a248e40e6824b049a07341c9818116ed48ee2f4858ea473273415789a6a46f42648758288a46b2894916c68715d9489e2a8847ca40b0dc414151f18aa233b28efc1db0b520bca8edc5dd00f2081a8eac5d50d25474603880a50026041a8dbc2d502e546d62a483af1742053c86151b3875a46fa8d6c045050546ae08490271a9e0644003880f005a17f40658110a353037c57651a180ee42628ccc25b053a40f406c8627202a30828cbcce90bae0a7a8c7c0751da14626151829d0bb645fe03a917099e33054317863319e2302a8bec18105e133c635d8cf0a2a70ecc31a9056a25701d48744dfd80ea37f286bc3bf0c19405680a91f6a0c743640b691d0913b096c44e505b8776408a60ac615182922761dd889c917f471c45f4d09a21e1372568d205040601ec27048bfa3f61202096c2c7025a0bc244fc3850d8518363069062913b18d482d460d857218341a889a68c1b0ae48a983950d7218340848619117e1c4c3668ad12232199c336889f113a302c86a8d08917f0ae408488bf2232269a45fc61905620e5481790d7039a45d48b5828505e244ac06580c3037e097c09f88bf243e00b42f491aaa1c3189c87051758c321f4a8b9c14905ed45ae0e68286a2a7183450b51458c360a1a8a1c2631a1933b667684dca257096c1ca91b48d931b24814921ea243074c1784b1783a60bda568c109056232745688b170726441c88cc395039a1864889d0e30fa644260a282f0a20f185c36850fb8c360a12870c0d91e211836306835121af0ae44d350d5877606ca639c17303112e2e5cb81b2827b31cc3fa413986d20dc45c54005827a001409c50d1975a430e80a81989cbf2eb472f81988c1b1834831c2b7137540662aa8635203104060a482c7020140660828f109737070467f460da0320ae41c9860d058a269c0e681f5174a0bc40bb824a96ff47dc8318c208c1b0e8c12d8393070a269c0e682850bfa186c3068615000e)) (q (ReplayFast.packedGroup 6 0x4b76294889e99ff40d467f837ca59b1d6c2ae4aab85620ae427a8a8c950f13d427c896e92f313bc27a89789277043c0898d8a925328b49668a3a924b2494543893b125129ce8f38aab222216bc2d4863e924b29cc492523d8376070491e52db8a1211f296cc07700e2062296bc4f514dd1ade2f186b695f72bec9254b9d839a2e7257dd1ef07560e9c57d523d8b1a15ec91e52d5a58a28865108a3b054e28b2816c79f070a40b2969c913091a28c2586c2b1161928a680d91e8922b245451482b11225245615482b712294b462a283a10e014b3e27a891e9237288451682b512354b36155891aa5972e4c0cd4f7d8756492a53cca21066a2942517ca2f09ee28ca494c92914f11bc67968f7d1eb637246b7803d022a1bc2586c48f091a2c3259cc4f909ea2ce2564c48d15652a1e4a28a87056a2b22494c2a7055624a253fca7b09ee29fa5a7c5290a4e14945a74a638a8a150453184f714d54b262778b30a58f13bc52e52c5a3de4b0e9618a1b05522862961c2ad056628a28f7c5450742485272ac2f50c9224d68688e54924b47bc49a82b3124929ce15b82b1057229ca960c5f121054af627784f9156d47be15482ad124524ee15782a7127543fe00e8011029541e622580c920f11f5e19687d696a72f148f790ff08e12ca62db8674964b2c945a98b28964b197c5924477806e11da395c0870e564272953d2a7257a163a02dc05b257f008c00e81068c9f40a43278520a57b15c40138106a5770b441be52b986920f4295bc35103a6026412546518ca20b422fcc15d0bf10c2e0a7830aa2bf457c8b24cb1875a32c2937c3b724dd2c9632e8b24a56b1f948f786cc977715445dd52b3870a1b12958c4a10a410d7612c838706b92a461db81f5075e152c5d28a91063d1c4e1cb8712a55f0e5c1be52ad83ea0d2c47652ab8b6a19e2954c1d1049948ee2f6923a9d0b16d474252a7804a007c0835287871e4a1a5a9c66116a54a9632984a305a10cae1959256a547186491a86cca3c71a1c8f14b1ba5462c7c1998b1aa5470ce41978b32a5430b3418f529f83ea0edc8cc529d83ea0edc81e4655894a195269dd29d0232046c69d4e419c82043c6c9529d9bde04546c9529b8d760b3c1be4b7f804600540674159a02e404c5bf415587024a3a004c1590012055294cc1611b394a5e0e7809904a94a560dd81bd04994a4e0e780cb050d4a4602280cea51f0e8c946c33907854a2e3ae9013237d095e3438256a41b17c432251cb849a4834129425787520cbc160818b0a962eb457687590fe2036412b874d23960a72944d0ed09854a1e1a983d0a50b0ec41a383d0a50714ec30b9184a35b14ec30b844b23594a06324921b0d2549fe1db81f5068e49fc39287f3175a47dc33f8627241149fe1a383af0a962d740cc80d9029a49ee93d894aa4fb0d4c926527b86e22e922fcc2cb17490a6614c85f8a41b0124906430b87521a2c1858ba0a4e316cc938527983fe0a7293bc2cb06f949d602792738b5a0792938c04903c949be80b90131cbe0dc45bf526d8b5a0a1a38fc71f207d49ae0b48551225949961fc85baa4bf175c6685257873a0f0a5bfc3af16fd315e1d38c56a0a3015c828524d87660f4291ac289050a220e0278882a4571bb4915922d844e08946b8522b84461bb2912c3df07b612fa8f3c04f009a0bc259ac6871669478e92b875c9e471a1c3594139981604e20adc15b1e45456e1ca8019243e0bd402982f2a28f00645b351218f460bd2884c02700320332878c1d3221142be2a583af033140661ca866f0a721b4a610c1811e212d761d78c2082b7478c1d9815b0dbe0e545ae44758a6e11d428b84c69e232d9c02482f09a1318d47884ae5997a163a368c5ad0b520bda306c5511a11056e80c815b0da218345725019869e056a6dfc62701b20a826d1c49b1b330fbc82a4d7584c202da69cc1bf037a0a7a5e3d1f7075e152c8574b6785e243440f14ac78bd218fa561c1f9054123d635e915a83ef126c29b83ef097d056e791815b16ce0ad48f183b30352478c4d3899103ea3dda0add1e303ee18d40ad41f7a3c61b4408590f11aea4064890415b96ce0ad45e391e302b606a469c81f71aea06a406c912083ef0e341d9922b05460a84912837105ea051409f814903ee23d48f38ac683ef2b0c0fb886100592b0e32e8ac29a730ad48f183b3134e493406c810f05460a8469b82391b312f1e1c691e307660f440ad880f16ce35d469c863921da002c13882731b7e2f1c6f682e102260df414c8da29a7306a492680d9021634e2890caed132134e60d4838d23c60ecc5b382b5134e35d40ad922b05460a841b8826303f234e41788181029249944ac8dec9a730ad44d38d750b6e08e443089910b1e2bb4324810f1a712d9e36889ba82b70424368838d23c60ecc1e8815b155643e4066926b2456009c0c88261244a32f431d8c0b03aa2d9c17b4cbd8d7632f2555c04d009e0bda0adc38d23c61b440848aab224248b40ad512186e20984066804d2241056e069838d07660f4491a8255049618f42f485ed0c7606f4151914721f20064026815b0b1d48d61d9838d03760b842db81d321f2033415180270322497c605522d8766011487c80cd0c6a48926bac68713d52aae1c691e307661b44084926b00220134022804f05e20dc40d491e307661b4493480d90c6a) (ReplayFast.packedGroup 6 0xac44d55325856e0aac4e1519789f22122668c6c106a2155c371838d266606a425d80d92456465c668863d226e2d14877522b969e4b4c915530f8e5a2472915c72d11ed465e1a8934319a234d65a28d35232e486627c89b2a32f02ec6988de91ba618142168a029a6b13e44fd4d2d89f22712668c5570dc606a45a78a610abe1e943d390172026406c2ab86e307920e340d48b4f232e0aac6688d35058a07d46964d35a64a47a474089ec9a5b0d4490c907502ea3952668c9c723d2273a530c48f091a1cb45304a2f8a8634d42ad46c18aae12ec36091ad0dc60d3c1c6844b079206a4989933b261e18f4915932f1a5a286c5178cd11ac54cbe9138978a457155c25d86c1235a1b8c1a7838d26764c3c31e81a901b24d0447c932f0abe34d63d29017245534b608c932f023634d41188d2ca65f123c4cf530f88962a042395307a3f63b4489f4a2f856a358c517907d0a8a15740ac87a4a5a713d4484522b96ba25f28cbcb5d12fd286606c8cd11432358c50dc4f9133d28662af87a5202e358c5ae8a1b14320aac47b4f779eee2442668c079267d1b0636086df0aae4c1a564c27100fd29fe0b490d69247155465292f68d8312ec2ab86e3069e0e3406c9333079206a4491863f0bfa071c89b925b06e20b141648cd119d21a4c98a8a7f23e648ac3608b451fd529fe9a092d326721b02491c5570dc612ec1a781a907920e3499980d90c7a4cbc1b882c51246465c99782c5262a24c453f892d261d29fe03f8ac914fe4d1e138826f1bd12d16247848d09ea2d12564c223044a35b2496c48f091a27ea495c92d159224aa9a2c4a512694cfe103857f267d4d0e83583fd211616d417b5341a68208bc1188d94a68335bc1198f78a67f01e410391fb0aea0b143398d14a67b294431f533b94e643e2849d0932673362c08a8de4a66f122490e895ea66b17a482e51378b5e44dc31249238c7e4cbc1628922a66729cc0684923a5a63db47ee8d8b1bca08bc139811512454b4e5a7909325a625bc2a2921509120e9c4af532fa65617cc68a857f0ce54cae2d485ad05e5424e08d81191a6525be4ae896f12da14ac90e49338a86424a497c21904663d0a360c92f124e1b0449953298c7a11b4804c5ab08053c3e97b92fa999b41243614c379d3e3e041838f2c8a7f149c2928a0480af015c61b44bba0124cac25d84430c7e383478744bb89761b7c99590090c7a17ac98980d9079e0f240d49329089611f491385130a2a14fc666932f14d62bb427793318d0e27a2535c4ef09ea29aa997c55b0f4a405c5ae8e89a43a2612666c393204e4b8491b4ca99a5a04646b644bba6560e4c8048a810aae1b8c30c86d30cda32a42218405089612ec23e4ca98aae1b8c1c9861915021b4c333866d0d32179c666932f195202b486380ce99530e4c144876906d60ddc12f8ca91d124a9a997c39307b61014225847d0a2a32a41b582850376493a666c39319994cb603c9236a657111c80490f9150218f42f59185265310142205327994a2e6a446c881056e2232804c447201207641c98557150218f42f38287050a01341b8825f05e24c8c1e786e2a013111c2ab801700322a0431e85e70bd640248a1858f26460b24371838d0882015402b83cf05e14c9690e89e4a013005c00c8a81262a06342aa847d2012163c16493230dc60e341da8450a647005c00c92db872a487c3694a818a0a4b6a53bca77150246d450c530f921e242448388fb261e2402990d21d124d49564cb91b313492d662a18b589ae306cc0d092fb206a4bda6b1d2551ac6086c1188d5a9ac749546b182171ae13b5629d846c9a33141c68c4d519daa35841078d509dab089410c8ed4a5a74b4c48f8919123a2484987c6050d814b1e10584da84a306ec0de8250a58b18f42f485ed22864bb2909c1bb261d414e8f380d490d321a48f7888c818f031c0164a218a5226a213bc5b304ed023e163808e838f15d40e34197a0a60e6c0cb930b029a0d1418e4197a58a28842a29213032d4b0e96192c6a63f0a1c14290e306e2479a98bd06b262d4c7633882f2a63714a42938a0a9227244c159891aa6332f1498bc4c105de12fa98ac0130022041a59bc48d166d32a61c98ca8a62714a42928a10a16342c47b848e189f213d4470531189de13d45a549fd89f213d44fe4d1d809a3472987c1bd04954c364c08ff9855225fa53cc5f1088d29667de8fdb0846362a52bc3931ff115b62b6847c8de32bec53c86f094a316c41fe44e994ae29645288a5b14ba1a242744ca18b62328253cca79067a0ccc50f530b95f64c269618a20a5ab051402c5053a4964b52555c54520a5251e59c8aab128e13d4156892ea60f06cc0828924a60b0e0c1c289bca60706140bf8e5aa0b341640cc53018a8a484c0cc52ff91ee4bf605d898a85cb01247fd42dd85ca0b7297dc19f03114bde0a292f6925b123c244892ca5f34be497d8215045a358297dcd5104423b5297ccf131b2a084c7a152f7827e03ea97ac0a308854bce2da8672986f0e4c0288055186d24a648a892899930e4c0ed85a9050a1ebc1b88cc8a5e318f42f6840308e14bbe44088870552223259fc4ef09ea2cfa976c58f1a724a9a975c13f028a3a42974d00708ce1102973c2c7027e04d2972c16309b94b8e2208189028a1012970c07700f2435a96fc2b7143129a6294852714d1))) (q (q (ReplayFast.packedGroup 6 0x67e09686390c7618d4059819f0dbe0f3c61287191ac64c4c1c980d9079206a491b807725c2111c50d8d6312264c845a38a5889770b84447419f8aae04b405983930d32067c31d8c250e32358c31a84bb2691071e0dd934c833f155c0d9819f034206340598393025a11ec31686310c6a18ec31c85570dc61a645229035088e0d441a281830d92496429f871906e2155c371839308f61b4c52b850703b209e409a84dd01f6071c4bc8cc1225220020e3c947212502ce0598889025a18b431886350c7618e480c829908f2155c371838d079206a450c8447038e2f7488c83f918bd28663388669254d02ce444812d053211ec31686310c6a18ec31c80d914a60e3436f83c9247a301c989917514322f748c28cbd0a0e142c9538b4f0166311c89390391ac628bc26d92bc943345d414c80d9088e48ac50c880f188e317e65e92a694331c646b1892b1431301e0d48a52969f110c1ed83f10b1d294e2ab81b30aae1b8c1ca8699111204b414c86350c76317c89392de900f200c15388069113155c1e781b3034206341e7812d053218d431d85570dc61a641ca8c5f05ba449c127892485c30e8c38e428ba43a287a096c28b025a248c1c985570dc6294c12d8c1507660a7c170844b0c36383488c82850bae0fbc5a742e1851635c44448557025a248c3718a5302060ecc0a4825b182a0e4c97d863d05c20a0c17890df058a0b1c0288a810312411c26042e18bfa001c0a481d9088e10042628b8705c2408a529c12d0aae0a2c49186e31112294c31e86150c3635c41e48c9d180d33a603c9306980f052461293150726062496c84472342041c2008283098a2e1c6034a53825a0a2c6b8888919d1244e6a489131efa48745294ce9872648dc0a492d896cf144c28e847c838f052417b906b098902ce16292e1020e0644059837c825b35c4444828b0aae04b45b381b3071a1b7c1e4814901fa040c31f85fd000e06240e3844b0a6e33a41638d0c99d30bc423e850f0a264c641be907d04a523d65e2846e838f17f400381c711ea0b141638ce902e609542a881d3264d23d647a90d10c492d9e2ab828b025a35c444481b3071a0f245b351438a52243a6a4c52914052d9e0a492bf0c7e17f4003818925b2041c05980b516ce34341be851308f934361ba82c5236d2d9e0a4863f088e4c5488e9336825b0a2c31e812d089614dc8c2911907f643e25a3c48f023635bc6a48d61168e36124a4c48f05562a22096c557051618f480c86e307920e346b8888916ce040c8a18d0d01a6017c8a3814902062524976907d047607d465e812d02e64b142a88ca4a5db0a7c125837120d60bd433492c507be2a04260514782921b4498785f30bae1754540829f20ea0dc41789317208e0622686c5e70bd6318c6748d150cd205248a392ec99d30dc41628ce896cf0a2c6b88889262a05243688b670be210040a4933696cf22241458d710aae0524368863d20324c54371838d16ce0dc41648d0d254e179c200933795024b64260850f21f94ca624789faa61f0054163814316cd4bae49192ea9ae306a44448555194a06342ab86e30d320e546b852eb83521b8a7f6c0cf03b23fb48f348898aae22246645245a43a2462676c527120d33261e781b2926723ec4838933121d330699b921d12b9317e0c68c5e91130a2c2ab83cf111229ce37189238c324062444c3cf020a0d444924815902e122440a46c1a48a08bc1198c808977223c44482b110010a2e36084bb12460a2c30d8e0d07260f248b68cc914e6096c81e82850bae2d3e0e685f294e73834225931515024ca24b7c3df0b16160434984da8517248c9a884bb079e1b041c986df247a0f245a780d90516040c07e825b182a4bec539902b050618f402f81d9197a19cc9878cc10aa232949758b9b12690a2e49193510dbe2d3c25d80d9051633042a8896f00ee33b2660ca6b14c625e449686fd16b90a2e9a88923193a1b7c36083cf079212ec145496f8aa243f2145cb4f072625bc02f9099246e330465e828b0c7a19cc987496fa686036403b807925c225ba987d34114c324ac877496f92de362c7ce8f6d1d6a3d047de8417045e2d1a4b7ca61261e12244b753518352248a539ca73019d248e36083930976155c37186191246112c29d92591daa11cc336805108054d3e2a1855ca5f70e4c07e825b0ed20a1402780cea2533d0410c8d8a9247155c49181b29e1f1a4c27249238aae1a643608393031a068481a8f0f12464bea787cf0f0aae1b040cf81050dc6186425d8351068a47ec894863ea5e34bc47d384171f9144a60c183510aae1b8c30c83931992173c54086d305d201fc4a38d8b1e823ad473b8fe31f7a08948944f0f8aae1a643608393031a068481a819f0dc6186425d863f19921554652810507263c3c1a883450b9e24ac8fd8a8109c21b4c1748d51168a25e29a6c1bf05094cee20a8d84a5e3108c2178f90923748745954913a43a2bf2488c91b12220ae448952df84a62492488d2df122144462d9862499a3344423846c18976155c3608cd1235a1b8c1c691ad06a24cec88892f0a69717f4003511186a2074c8788b1725aa16d488852f1a5e218fc8e98e0aa69306cc0c68d70811f128c0474cd199a21ae41ca86df0aae1b040d9818d0aaa0d446528d70a67f240c999c8fb055223f2997c90709122412992d3251362) (ReplayFast.packedGroup 6 0x4b5225ecac126150b8e00d801101a9099e27684f311dd065e0de910c81d713d44c640b38aae34c4371807b09d202cc075816923e103ae03d85571a621b8c27480b3058a0d1424080f1023e017c1ca869901d6186414382890c7e07641b583c1063a46340ba912081d701ec2ab8d310dc603ac27480b3058a0d1424080f1023e017c07780f701b214fc0d3839504ce18fc0cb921314f243c45408a7d0cae1e8c25e818905e2057411d802d20ea0e6c171886e897b150c1a282c5026e04fc0ba802d06420e6c69441978aae1b8c1ca80d9058a0d149958d150f46065c9748441097a0bc20cbc345058a17cc2eb8323032e053459f8ac11596298a133c0d90a7e155c37183950d321824363826724c2496c17a8b1706fa29e409f839b005a465c43744e98c2e14ec8c2811f090102ce059817d23e202cc1a88d3100f6069c2ab86e301d61e3424080d9023e13a431e8451050e0ba42ef44518a7e1142274c0d90aae1b8c31f8619088e21f2228d30b167e29ac5ae87250fe60b1c1569254858f2cfc44782b309ea2b3a059c07b1a6203ac3c681a70ae218f405985e9242629e4960848101b203c4077811f20ba45ac95b82c70aa23294016808f827e023a163c695058e0b8e27c9310858f14fc57d930d09d102ce2b8863d01d601ec29f8d310f1a069c163923f01b2047c8fd8287200e1bc4220853f034e155c37182e316722b0453592d119920ab421280b2858f15c431e8d3100f6069c2ab86e30f1a0ef41ca82c70aa2329417192270bce17ac102851f14c21142171c2e30bbf2a0453e42e38aa216a42f985d50ad90b1e2b8863d01d601ec29f8d31034e155c371878d072a177c2f385eb090203c41638a7d1a2a14146528a60858f0e544f282c705c631ca4f2d2e920064b8a2efd3430902036408f91fb0de22ce45608a6b15964b422b8cd3100f6069c2ab86e301d61e341de83950d3218fc2fe86090d8e1864003857104a62c5c24080f101de099c82e858119fd15c62ab86e3072a18fc36392610c221864304853f1a2a0b242b8855115a23294240858f01b2177c33f8aed261115c631f8619088e120406c91fb0ae24c2a3c6c0f7090103ae03d81a70aae34c437183950292406433789230a72131430b922509862d1c287849b093e03ac3c680d901e203bc83982f705f20d441a28b9b07ea21f643e8527140e27948da898a90fb4c2c961854310fa4b445658a770552223a565c2ad05662b342448aca90fb4b241d3819b0e4a1fcc740486f8a86156c90a87a510fa21bc80991b29a93404c7404d31835a01ea694c8530fd6216a664ccc91e4e08646b54cc9845e494a588c51308fd2a3e2da840485170a2c2a28a8f0ab52bf606f8f7c951f1e9480991f692931b143f3875b171d244e06f8f00911f2a3c8da8a849113043c08581131a6115c66b18ac0840b48fc223412d8aa21372059cafd236a2c4203dcda1122604b4059888f0dbe0f3c1e488890c4e18e431a86310c5a35243e8807b089619f42368551040a05243a08d110f5d0816225863908da11cc02892230c5a18c40c4816d0ae24974201407ba21e1f4461283932636332498b807b004e0f740108fed08fe081c2a88d6080f733240ed931b0726071c612858f05922524103820500f6006c190868d1fda38345438a6b168a35c24a4cc251ac60e4c0e38cc91256076c7f5858f0c9243ba499c11b023234a2489c9330aae02cc0968913090218e480c862d0c6205240c486e3079215c42a8849b02d21f4494484da8ae31f4488784c3098219c43348ef307b615c4862858f20ea00a40b94933911218e46d08913025a02cc2ab81b3071a1b7c1e4923d2626111c4998949169f154433e49498c722f743188635122604b40598b4f221225c465e86911a6a30cc62382071ac641d4560932114ee252462f4d35803600440664b4f8fa24612499d34301a624cc69a92d2926724cc0699093265d27fe27c89fe94c729ac53183af20b21572499c0d3169e24ca706d341169e23e26b0cd6304a62b045a78d609b4318ec4444d9d89ea13bc5064a61838229826b8c3af0e3935867bb9320969f2d3c6a181151b4132862358ca094c30dc416491de92270f3c447c12d20fd099613285fa82db0e4c0e387af05ea076c447412d825a155c97588890c76244c05986350c6204b4612816d1ac635241c98639038e15540c681a914c124ee49d8c5f0236350a530c62d0c6218ec31c85570d321b8c40086c914c1244e444812d072618e40e3862d0c6215540c680b30aae0f3c4894d499112343631d844695832b0455a84e7156d2b0627984ed1581015e02b83fe99f7163c12f924e99930e4c98f4c5f927638ea603d2f11afa4cec6ca492f925e365410d8d60969f042c0878d32968f145c28484c2825b02cc0968639090129f61ca86d294a74b343f94a2f94fa157250cc54323b925e61dc9298928f0da41af82f282db471c10383b902da3672447c2c9186504b609680b30aae223c90988890c6218b40d48555031a244e37186990fa2067e1ca819e911f06a4444863512492226059848090030e543168631089614ec92c8ed524ba4c8c201412d879e0d44096419f8d921b4a096ccfb124902ce09686390c6a18c431680b30726067c4008a1911121ebc0ed92a7059245ea444c557199120060d48557025a18e40cf90190dc5)) (q (ReplayFast.packedGroup 6 0x2cfa551caa3082a107c64f4aa3997610ac64b41e182f6091c11c8c5d04863204609820d197e17440c08ceb15462fda093c2470472090c093820d03c21d8c6408c5d15f605ec6094afb8de632fa093c1e121421d8c1218239041a0dbc1ba817b063a2bec2e2812712ee31f47848c74824f1aec28985191812049c60c8c0d09ba01bc34d82c30bb2305a093cc0f024e303257dc23902f607848508c0518e6314403690cc84131a943518c7c83c31eec1218239048e083457d8c8118ba32fc10482470472083412187bb15f6317465f81e1048e341465f823918ba083435d82931a02464c63fc2fd2071311e35e86bb03760f6c2dc858e976b1aac6874afb95f62ed46398c4718ea31c42cb8bed18f131ce2e185c518a1311e3d69195194e2fae31c8cb2976b1af435d81bb07b616e42c785d916bf2cfc5a3c6af0d46323a59fcc7d162f1a9467b4afb95f631d43578cba95f72bec64486af19e52bee7078c490d5e3162572c5970b2a32aa566c075047a0292041c06704360a440414acb84e236ea560c075009208e40524a7d8b6a200253bc41108b2167486680012145020e2e280828d430e8c29486a094d713d42928b8e851715141454a638666495a530c44b20dd1cae13882250e55220e174888294af00dc11a85c3223646520ebc21103ad230618088c094a701544f2c04b031123864708fc71f3610947e9497180de0a4c16182bba1020aea470c8e11f6210447f248e1883223824b7c03104323b4a497c06104320212471c5d121951f1e22f803d0f8e453a470cfa508263f1a447c2710e0504f609e91dc90fb150c52991dc90df15142ae90851759143e2878566801b34d4006486b90d635546b982111ac921ae4358229043a3b62435ceeb04263cc2434c543145d2006298901c8d430e145c78b590f4e1ec480d86fb113e1a841e147eb858a0d148bd47d58faa227a09cc2c902711ede1c886df220d1e8e0bd84408f1b157c848928e8cd71e3429289090fee1fec8a18ced0a46185c86383f90f6e23dc3d1866b0aa21a14485466b889619ac23e47b78aaa19ac8b647a38fee1fec57680d9090230cc31a866524b240bc1c8933e8f1b33b4225863108fa12048b6855101b223dc91c890a8cd7112c35c86170c5a431c84a83f924b230cc1b083650c9e436a30ec61d0cd61b4a3acc3af237d1b261c0928c8d331504277855a8cab0eb45ac44d78a92135a2fcc34b18fd0fa601a83e88ae3086c5f544e9869617e225ec351162d12ee2948d1288f703f46ba4469859e1952228c377000e17f41b28288873f34e43db42e38a96484216ec5470fd50b1e1d48758853310446dc428b8a5211a2133c18f253509461cf8bb4840f150c843855a840b48744f6419f87161b0a0b6c52910cd02ce03d85570166189c31c863b0c6a18c4316816d069e0d441a286e30d32471c1ca9019040a071c10380f501e203bc23d83bd088e291440083770a7e1b240cf80570a0e09444b78267125e12ea128c37104a2347413c8a5684a313a40be81831cb5081e2ab834f0dc60e540e390190d320d141a88125034e060c06483bd0a7e29141bb827914ae1b2490f8551196a12ec13392f8840b02cc31c855702da0d3c37190190c6a18b4318863b00f6081406c80f508f6111c400834f203214fc223834506a24c2c22888e112de4b6c283817d0259081605986390aae05b41a786e3203218d431686310c7601ec09281a702fa08142238800840b155c1a786e312e20d141de878d20320e541a891c70d320ca4313853f01aa0094013819125b60b7465e85070a0a40e426f8543040a0a2c53b8a6b167e0ebc36c83830279081697c92c3058e0ab459f416d816618ec1028207184a1c646b183930c72071c03d844701de03c43138557035a1b8c80c88010a7e12ec8fa816c840f01ec059863b040a111c23d80ef01e203d406c8299040e09441298255224e074c1628571035a00b42c583df0c5a18c431a863b0c72155c37186990f960e5480c880109b621f429f826710de017c1cd837c840f01ec102811f016618ec10287191ac60a6403d844708f603bc07880f501b218b431886350c72155c02f81ad0dc61a6480c88010a7e081c162857105c6238443442e3872a1b248ad92431a29081e2ab86e320320e5434c8447077a12f465e90352072461c0cf4205816601ec2ab8125035a081c31d825503a618d46128971188e094c128862d0c6218e43718699040a07ec2b882e301aa41cc363c44b1da90b8e1ca802703224b6c2c7921f062e3462102c639203218c431a905d040a2004171420780f602cc09281a7035a18b431886350c7618e42ab86e3072a40641038d630a861b1c0e380c90a7e1e8c447855a8f47189c3d290130f4647dc43547a3872a071c31686310f45223e3d18cb509f222520b6c395038e18b4318816c8d8f02cc31d807b0c7218d4318862d0aae06b437182071ac60e54363844b1daa49641ed92ef243d1b1e03d80b30c6a069c31d86390c6218b42ab81ad0dc6081c6b190190c4e14fc3638447143521f61ca905301aa0da43c64207837a081c01087a38fa24b6a3c6c3950032005c0289323009e487c28685bb15c91bc60648b5e8977225444b8489097505b690f816c8d8f150c2ad87a5202647dc984426784ce239c27388e28bbf07641784571827e05740c444e983b2) (q (ReplayFast.packedGroup 6 0x8435e851d0d7606ec0f081a5197e16b411b858e834b03440398c0d00ea31440388bd9011a00c428e851306de0dd410481a50652087c180831d124e287c06f8a850c6a121a0f0c0d1011a0b4c1b7807100e601d4018837906ea078420f820906520c7462c821f181e1bcc180873b124e1d4c14e833f05622a12104c40f0a1614645518afb1a22423463541e181a201c4289807300ea00c428e81e1041208de2e9848684130dbc1bc829d17c231741488187182631741b78375192232020f0c0d100421af435d81bb188e163c2d68ca303a7104c67540d1881e00c402480a506f20d9c0688127824e074c65d841119ad074e2128413196d049e64b8c9b0832327a068cbc522a241aa042ccdb006710946754031810a00cc018823b024e2dc465f8435196d02160198085196d021e6798c8b0d5231f2042c033006208dc11d8c75197e021464b8c470bba1a9466740858062021c2db803301a2330c11d8cbf010a046c10686bd0d72074c22b845b0c4a0a045d741d38b2e00dc20490a281a300c411d8033010e16dc09386bd0a3a1aec28585fd01a211b42218c9708b2237c862863e81a302140188033023608ec65f823718ea083462385bd0e8d022e01b911e810f021c0198031046e0782043c033006208ec65f40858066049c5b84033824e00cc0458b6d16ea00c411d812700662df42cb80870b8608345f680e50f7a1eec5ab904b214229dc04285b3170102162e186bd0d723c1453b800117021c2c1408084811700c435e851d0d76144c1ed85b9218a11f2043c0310476049c019849516f900ce018823b0066232c018823b006608dc6408087188e177468286a719d5021e018823b0066018c651803701160834043408b80c61bfc850808b23023412045c06300ba132c897408588ae1892019c0310066311c2ee80850d5e2c5a042c0310066311c2ee82370412323a019c4230b86018c0188237041a022c0198c7119160bbc0e981cd232a00dc3de87bf20960c94385808508ae042408a810f174e03445e940338066108c0318a5685df1aec35c8b288067022c65584230b86018c10690cd0ef61de438487bf010e3b5c3d680331756329c5f782ef03cd15ae35d85dd06361a6a045c031046e022c3558c708117083421185c300c615aa02ec6bb185900c602e8c51024e01745b2808b0062083462a82c318ce16542118bed02361ed224ad0ab16e90176093805d006212545c486a916f11256161808a80bb00c402e849508460184898449580ba1d8c3dd80310b8a022c10686bb0d7212543c3859519951f0e665869d199d1e1e65b84350bc910be34e8ce480bb00c402e84350113108c65b405d81161aec35c8495041a0184018808900ba1efc192842f01121eec7458c9680bb2b94106805c85871aec35c84948113018401885c501160834161878719c2046c04482e905ce346c5fe859500661ce62f287c3125d022603082c30b8a07c417e87391a3e331c04486ff2142238c26586948e73018416186bb0d721a7439c47878062311c106806101161aec35c85d90f0e44e44b78c0518d22fd434e8cc919da079c5948bc299db1aec35c8b291a1d33262dc86bd0d720ba40e68d0f178611ac3124c698062022c0308e8d0f0d30168998ce48f0f311c2ec86bb0d72333c34e849519951ce65948d1a892b0ba45944031980a022c122812716fa3174030820d0d76336c08d8b11092a340465f919322ce0bf401b8031006640e46518bb917ee341405683071ffe304a24ac6b90b960a4c16190b50e720efc3c384950aae1b8c6834b118a3a2c42604cca30852336a602c08b048a049c5c6cb7d197e232e20e8cda8117049c04582528b0b1aec348869309960bf457f408b8bd2022a0e4c6851a4d022e0dd85ad011633b460481270d7a1aec623858f0b0a325c01b81c90f7310a465b41c9841a1aec5c68c51199e434c39e8325039116162c28037082e30143dc837506de0c7c2f8868711951ee663485d10f72349c149863b1a3d301635d8b8d8d2205a43494affa322238a2c2c20d0d7631342e88aff195e1a4434984cb05fa30148ab91410b092bfe62685d1041a434c39e877900c61a14205841d1935022e6648ced024e2df45b8808b188e33dc5b6408b96ca1744037820d06f20dbc1ba85d50ba60c7c5c6829f170a022c18182930e7a2bfc3bc8dbc99ef0f845b88b6519ee2e3460285d100de083435d86911c2e1a4a67bcb7116ca0834181919316e210445ba4cf38d5e1aac67a4ced99da31c46238cc90bd23202676c12704a6049c5b48c75082e31241068ced1c1e3222676c63b1925332609385e104a532d622f90a2885f10bc8914c09824e094c2f48c0898330de41b7829f18a2331c181829315ff1a1457f4c179966105c5c84c0983760dd41b7831d024e094c2d68b470d7a1aec623858f04a6144c28c84e506ea0dbc18e85f1182e30646048b8d199e105c6574c09919a0c0c1838c0898332d9462884171899233634288cc982f144c28c84e506ea0dbc18e88cb11ce1a2c6478c6906023062602cc0516f232ec20b8c9e980b30145b68421192d3016209842d16e12d1e35d91d4824f08e4121817b024e0dd41b7831d12c7144c28c896295f731f420f8c7483c32d1c63a412783c2049c1218afa968f1aac6654afb95f62d1c65d4b3f99261a946934afb883e) (ReplayFast.packedGroup 6 0x1c343de80bd17b2039438c8cc71dea08c40748c7481cb3144639821b01c9078608e90de821b16f42e985d50bae331c6678c510bea191c0db86e681d3462c84687c281cf000c65b40b98d7a1ae4888406999c61aa466b4003800601a466d80b901ce338c119823104362dd463c8c55231610ba073c23304622dd48468c7880d32d9c001863b19cd000e0f280b901a200c45b380690c6e18ec073845900062f9438c81e118da2e4410b81871925039e588871918c2086410b8b81030e3212034c1e5006201a422c845b01ce33f43e08bb881cf2d9c0f2806908b608ea034cb67006203a403487c1177204340f98b9480d303a45b381e50172034401882bf19fa2ee40018be10e32317410c8b7d023a10fc17240038b3a01a4089849305321e143c18003090a412c850870f14ee039c2b782a70c0d0afe5b380e904771474289847f03e702e4018871903e6013c15f823304762d9215fc21b017108ee038811d0f9107ce10d8ba2821b14742898c6481d303a40f2810d16ce0344018811903e61aec67e8be10b3a125438c876718ba428447184cb0d0a460c68240e996ce18e42d98b67017200c41738c6d043231b405c821b16fa02e406880310436085c640908d01d2340c11d8bf7057e3412086c069021a300a173c51d0a26165216ec3ad0a522d620f2cb67162200c438c8c4d0172086410b8b6d030e31c205cc20901a200c40f282e717de44f416e8ca30b862b9405c8bab0bca1eec8508305061e2f52182c0691e0902e605c82dd006207941738bef00a60344182826904e647cc653430586f20d9c659843f16ce29ec31c828885cf07941738ca717d62d9a173c13703ca082406880310d7a1aec35c81bb0bfa0b7465185c30b2617943dd82e7112a2ae4559860514f618fc1828409218a32bc2438c4c860b0344018850b0d7214642db81db098e0c1465545958e3211fa243d0a10ec6455c34588e285cf10fc16ec1e5196608de31d8b6683cb082406880310d7a1aec0dd823705ba16b42d082dd0b5a079409b80d1006206ec1738b870d761ae433942e7826e1af435d850b0a32131c67186ff095e22642ca42dd846e0794020813704120344018850b0a320b742db84c705ce170c2438e0519c5121e88f904118750b9e66d8d0308b212bc55d42dd846e16740f2804101a21aec35c82e70b8617948ce87bd094e12bc825911f05b90b9e11b859d03ca010410480d100621aec0dd8cdb08b22acc44b90a308861dac02487c503c609a40d18c331a0108de0f280d10d761ae411b8cdf0b660b9c66d85c3233a129c25782dd8ce6338a11bc23703ca04dc5c380d100620b742f0843f156a12ac2578cf485bb079409b8b870412034401882dd0cb612bc55a8899087e121c01886bd0d7606ec3e085b30b2a2ee216ec03108b62aec2578d0f16ce18dc68141e58062142c28c81e5227a12fc16e465b8062343c3e08bc28b43116455988970b2b179c2c742dd8062079489e820901a21ae416e8ce30b2a16845d9865b08861a6a32dc031227a338c35c82e719be117c55f865d15751686018913d19c6168410480d10d7a0de435d836f0d7206ec3e08cdf0cb616b437f870b1142163c2eb85d318aa0a7c670829315251c2e35e86bb0bce163c32e88988dff1ae434dcab50cba2ae232dc3d50d72336c22185c3156a224455c8ab30bca196c2ff900e8b2b0b740f28185006244f46718c790d5a335a24ac03d19690b9e31e8ce685bb00c40f2913d05ba116417384870c6e2d9a243c5ad01a200c435e86bb0376343c243858f0bae174c6308e0f1a15121e44c84a919dd0b9e22d8459006244f41738487174e2f0c3558bb8890f00c489e87c1190a2ed467e42e7806244f406886b901d20b9c2d98d0f087e0c1216ec1e5041200c455d803104121ae455f852d112e034455986bd0d76144c1b783750a3206ec21f85ad233e163c2eb85d5063e136c552865d157a0ea416e41e5841200c45f98487170e079455d80310d722afc16190a6890f00c422c845b17f61f045cc41e584122fcc24386bb0d7219cc5f980d100621af435d83670d720dd40dd8bff05ea0c140f280190092013c2c78b5b08862e642b485d317f9121e01883670a161ae41ba85190b6616dc8688bfb17fe131c22c8abb157e198c54d442383022fda204d0a10d7a1aec44a858f0bba433c62642378b6e08da15fc2bf19450c4e35d85dd06261a4a15fc2bf0ece428420485dd219e3172204c6bb0d221a4c265831311c63172182cab9156a198c54c42ef990219fc289836f06ea146460984e50642134c1828aa881d3014c074423b9a0e1a74692421d843a434a11bc0310d761ae489e8b870ce5078610c8c6c834b0a4c54440d1881e03440d2906b03c208dc20e8417193508de5ba841116d90786068840f034a41ac5b887b9192d069620781a51a2208220d2c1e1034a00c4029814924e507860d280310a1614640f092750986069420780310b5a17cc2e985d50bae0344289836f06ea1464174831f09b608dc6678c1918e908de11b8b7508322de211bc41d0842335a104c03103c21f0428e850b08d90786018851d0a1623d41bc83670ee906960d280d1171906960688089a15a02245ba40d180620124068927320a206945518cbe834b00c40689051009249cc0d281d39546328a0d2c41503a5034606880710a26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x82627a822081ab06b407a83db01aa442470541e387b617c497a40d581aa028442440d5843a08d436f8019041215e42f881e300fe006401380d51bde09bc41442358032009c06a811710c208242078235043a17c4233807f060a161c2bc86250e5a1ce2182c5810af2162c1ed817f06920d3c0c286930cea131427083050f723fba39cc0f507b63dc46e38f731eb2167c3e3472d8b0e15e431283db0e5a088c39c472d9fba3e846f484f5044609bc5ef423587b6110210ec0f50b0e15e4321863f0dbe1892104c20907220f6c22080f50b0e16042bc83dd0b1611f42408555043a4a9c36f83b3030e0f42104c3db0882045c43080f507ba1d1c23e92270902155406c821d041208d439647d380062b223dac3790f691f3e81b91e88f0f3b3410c8d4c8e73225c4508605110903d607a8127822e218207ac627024e03d439c82e1108603d409386270f0d0ea61d683a9117103d63e780f5024e1f4c3ea80a111bd1f563e986350a86189c293848910e628f48fb87f30e4a1d6c0cd819901b20534306869911cd1f4e10e87cf8a86049c313802107ba009c3e988170a4e18d440483ad0db21fcc3ad87cf020e11fc2a8869910311f3e31387d3024e205c31a8809075a149c10387cf07b60f7c220860704691f4e246812710991f3e40a848d091e237a3c3c1a90f0d1f261388dc08f8b3c8410d8ede8f83165c02182271c31049e1ee83db024e11b488c87c08f8703645e347c18a46189c42984f50c6a15644174127824e17f430d862710ce20a42a18529071618d4362882f0fba0eb48e245cb823e017a182c5cb06091ee634388cc8f6b000c14247ad80060de41b382848f0f1ce438e83af10411e161ef84da8f07149442947758672197c33f87d48ed742441e14753a00a1e9a3a8d10b06391d1e294852711d51cee792820f1ea91ce6293884c8e5742241e8470f8772310a386c3970c321b32385c3972335049e29d8126898f052426346ff8af2162c33a86790de714e4377c6df0c3247fa06bc6df01ad1b9e81092408d370e8c34d45b7871a16da352c62701b219fc8bc44c787b60f7c3378539098d1a6e1c0928b251d0c2e160832f0615196e343833503d63cd232ccedb0432355a303c55325c917d63e98be88b97197432f88c48b6f0b141a082f48b5b0b141a085a187620c722acc3ad040d121e1d18b58885f1e9c80d8bcc881312342ae433fa10a1562093c3dd07b6482a08bc3dd0a9e11fc0938021004e06bc0d58ba8817b153426e40a1822e028427c80a1017a13c447940bd87be02f409642e7876642a20f9c3b3207902860f983db085e0834050848704820cfc79c88e1090e18ec31e840905ce3ea22b7c535092b15342b3433f8142104419f8fdd07b615bc243433f814207cc21783db090e09042088f4104920cfc1238495041a223c39487630de615c60bd8eb4867f3d6c2088f6c85cf17d42e482e6817b05ec0f940a187b63e440f9842f01423cec12085711f9102860f980a1030e3d92050c5a1085e07cc1948efb03d20f6c7c8820d049a02f405082b71fa61c0c31d817b0e523f3475887630b9625da050c17b03023ac4739830101420b5c3a8833e817b0f6c7c885a500863f4c31d863d1f9a3f2c149827116aa02f22d0c42f03e6091c7e485c504863d9410685810b1605ec0c08eb11ce61d5426586a50d223f422cac2171e8110be20785790b0210bc2ca85f31f91165621783db1f2215c62138fbc8adf18f4470449587b61f8403f442f87b610bc243449384de37c2243c4871f3a10547ed4487883610447d3442f881e16042bc85f288133f7c2088faa87db4bc42108437085a3e4a174c413083e35fa0f9c1f305d10c164788661118d0ba61ed82e91afa36142088d8a85d30f6c174841d08523e42174c3db1f3a105c7de41278a9e329208bc3dd07b60f7c47085650ac6049c08b852085cf01bc14987ce83e707cc1ed82c31af210646bd42c3884a104c6c141f3885a07ca15fc2c50726476214cc34514fd03d61ee855501e908ee3d38b8e81eb03d423f423589de23a4246809f1031088627788ee843b0f6c04f844084131ff4246887683e70f6c21984211f1d07960228cdc83c3167c39541a38dde15bc303410d80c600d465640e989363f648d840e78cde1faa072c4c12392130a070c599044e2fb2068c04307d902f61388223213902e62678c1a8117324c3578d06807b33bc3578c8480072d9c00185b907b61aec0dd8c32806308842e2811b0e71000e01e807d01ce082400180d10062325c05c8cbf0886022c66187c1175e116c1198ab28117000c64b80b9197e165c073803d00fa110c1e9820901a200c428e85130d7211640458b4911b62acc3b38235044231d462882c30b2a332c66385f50b7e196205cc03d0006325c01b80e701a202e4661859d08b2428c3b587c501c209a40d180bd198d03860018c9701ce02e46618459007a00dc068859d21461d9c3b185ad07a600c435e86bb037637ec49880190b1e17542eb810d199e3144665821d05d231d201ec003007a2d9c05ec63b19a502e6001863d19a500f60018b7101ce000c64b8cbf007a330c024820901a200c405c8baf017a31442b881e117b102f65b3803105cd02e62cb87c701c20394663871917b100f60018c9701ce082406880310f8202e45d78269007a116c743876b2096) (ReplayFast.packedGroup 6 0x17408d857d0466109c31c85a3198d020e0018c27030e2db408d857d192d01a600c804506ea14640de818500ea2b340bf813523ad0106045800306f214741b3850b0d720a1423680411936309c6518ca7036a167c138822703a62bac57388ab14f617fc22e8bab00d2093c5b68313006a32bc25c85c10d02025a034c23d222e31340418bd48083142c28e846d0116000c0b680410b7608a410980690032084c00186bd0d76116421381d711ba18fc61f858f0bb21a74620421380060de41b38285042508a600c850b0a3a11b4001837906ce0a1435e86bb0b7a163c1148c3519b609c422c88ac845306f42e28aa318aa116446e4041811605b4285851d08da000c1bc8367050a08a402085c10b8a2a8c116845915ce09c46208313183d08b6672831318a908a6001837906ce0a140458213986a336c138845900662b9a020c50b0a3a11b4001837906ce0a14551859d0006075c03f845915ce09cc5cf804104660ad45b0812312d9010600186b90bca38643de804120962f9c1f382eb094e19da0ebc59d008609c43e6416d80061ae466f8c3919fa010c2d28227084e05b40eb91950f7a412c83480d10396129c169867683af17042e2800b062631820b6c01919fa000c35e86bb0b76343c0b685bd0b8a163c0de8c6082db000c61c85a5008646543de904b20d2034433081ca817309cc5cf408b846e01760018c4519a602e4683805d060a30041148cb30b4a33e420981530ece42840458c6d00de238c8a684cb03ae349a045c08b19a602e4683805d19f20c146008003188a08a465985a50826054c3b390a104262e4425585190a1613048a5823f2316306c0b68b4a8427000c622821322aa31b41898d268453006466980b91a0e0174106808b0b56173c69385cd060a30040018c450d7a1aec289851919f2136c2668229045a23943bb858f05f6175c636821300de2e440bf8c1b060e3c2a02ec05d0453334c1d48cf883af1aec0e4c5d50d2101760eb84cb045231b402e81c8845302e468381d70452348c2e984cb0d761a440e441a5853e0692114ce0f19a5075e05c8d0719a6022c11481d71a461724116877b0e7e08fc38b8c6c847f144c28c823e845b238c2058c6d00da452c60d41d7803208a405c8d0719a6022c0018c450d7a1aec28986b90a32174c0eb8893157244542c78d250b2216ac659822d0ee6238c636823fa2960c4c272422d8086412c83480d10cc6072a0ebc00303ae3112114c0b91a0e334c0458003188a2adc0ebc23f049231b45c888e3006a1dec384892f0236339a05cccf901721a8c69340b98116000c62280b9042a08b4636918b172102e66698cf9083e022c1898c6d03ae1a5417e831501722bfa0ebccd319f2107c2e184cb11c6000c62287790f7e101a045c1d71926022c5a38d270d4e33e2045c08b19f1075e6698019045206f40eb8c930006311435e83790d760d9c1ba831b1a0e175c2c785a90b56169c9958d25182e345c14282d904e22b5218dc2290d76144c1b783750a320c6c3e58320863708a418d8b3e84530bf46498003188a075c5c8822918da334c8ab873d064a0fa467c43dd952a0ccc54b41d783ae31b435d85130a320f743e584da87bb33e466983dd07be324c2b586a71a4d0f7e6698cf91926000c62283670a260dd428c8c1b09ba133c0c08c0105e20b5c59143dd803206f435e86bb083e104c6838cb30bae16ac2c741d799f2000c6228c9302f6306c66981d70753106467343598aea1a4218fc36f06ea19fc18f909e860b000c62283050446324a182c003188a08940c28b90841300641db825b058a409c6a7819108a2479c01692e124f1031e1b8836305e1030600c80c1018d078e00c85b30ae5049e00c80a900bd00ae01581271bca11646ea412788ba117c7ce402b9fba37c422d8fa8804f0d641e140198032009c33f802a804f009c10440f587021e32050c3451009006600c812701ea028443940f581ea009e0138aec81eb1a1442d401981ea120406c80192472082200cc0f509020f7491381e30032226c15c82ad103203dc45e4209824e2082013c0d9004d049e09383050412063400c86a110ce1ae429c90290aa6216c34d84c7106d0c161ef84ef0c0e216a104c1ab10c20ea4104801903560ea443085430f062e3c3d29013060a216a1edcb8f0f4a404c2a1830487530f7c30343058d0a47720cbd0852291006600c884282db134c6934117a3de0a5410340d587620c12015c5510f09008627a921c803300842c0802b01aa41740d6801907b605b408b886101ea161c2bc858b03520f3c41087fb105e4a9c1d480df24962bb43538e270526386a06ac02b035a00642c385810af2162c1a481a9254e20843fd882f01be2bb491f8e248057035407a83dd21ce03640d4882115da1a1423e855110b5009e07a8480803306b406a81a9071e03d41ef801921ce493406c834902fa2084576812d0f7100660d483db02da045c43085870b0215e401580210032162c01392a710421fec1d7882f01be492c57682af0d461a9c2048e491c5a08fc0cb4409905e035413483bf01ea161c2c085790b1606a441092a701be393471c89711c390f6e06a80270c321edc36f870d0dfe0e3c0d6834f1fda3bdc1e8416d822e05b443043418a861022182c341227d08d6342886e84430f3c12a421d8dda088c113820f1e5d)) (q (ReplayFast.packedGroup 6 0x32f481a815321ce01e40f9404184b600dc1c683b300823804228837c808300dc1d98d4f04b60e341e8804d034a18ec12d804120220e341d9803705be0df4054850d02f2147c23690c303b601342238149080505e61d9825b008240441c6803705be0df41878e08808300dc2fe8007204e0ecc12d80410aea1884187829d02f245c40d6832484630fb460382c305d235e20bcc0410b4e06046124143828605e4118822f1aa505e60a18ee9046635320a1c223245901061d980370bfa001c811838d206a013409c4037871a0dd435c86bb00060bcc01b87b50b5e19cc1c6837500060bc41d98379006e0a0c8f383d102860d5a01bc1ad071a0dd400182f105e61af41bc851d0d76142c1d98041006e034c151829d012e05e483140ff854634e407f4041871a0dd400182f105e6000435d86b903020524339932b0b5e3484360804113290d5e00183790f6a0a0c31c81a4864b006c00880ce863f2e4c0cc431b8292200218ac2c5068a0bd2189c4ed091e157a183c60d09020c160a6862716f50bbe2d4904e85d715040b242d98a8a244a13fc5430a4a1bdc5e641e384b6415c14e903303c60a0a13dc27b04fe0df2049c09b012600b213ac41b092242cc7824019815a013400c424f978a09dc23840878bb241342fb8086849b096c5b1903c847f05e42fb86650c490596292855a807305740b280c08033006401c4139803204e211ec01919f508de00c92da845b00645cd422980324bda109c0190905080e00c8c3283c300645bb41d780323a4207dc01901f503fe00c80fe83a7006466c41cb803236920d2c019073d02a600c80a882ff00642b9417980320d6a0b6c01923c1054e00c8c0a828f00640a3410d80324882070c0190ac1034600c860a817300648eb40ab8032436204bc0192189022600c9094810f006484740858032163a016c019005901861c6872a80bb14a42a18b590ab60d5c666403d8a52252201bc04d015500d602583fe80633b441908202800300c401b80010d76144c28c87cb16bd00c601b8085011200dc0008003010a1ae402e836706ea2d7c04380310e820bc487a4031800600f43578b79186231642cc80350062335a01ec00318fa308c5b48c4918e21714030827503ae322431c803c811717143aa4085800200dc0bd836f06ea0c744b18b5e81071aec28586b90a3219d433b85b5098101a633b90f5098100de045803680c70064909923a8087175c120917e806f0004001836706ea018c0219295049a01d4034808305e200640018c3506f20d9c1ba851902f6027404c8c13026a00b401b8bb9050609bc49b811919b500de0538ceb17ee000c61a81b5015a2f8403287d9194600dc14b8cfd04e2336c089893681070604031406980c6000c61a80831901010e0318003186a3204111804300d2020c54c406980d2018a021c063000630d464080690086020e16b842280d3000c1b3837522f9010e0018c351902088c02180851945018e0018c351902088c1b3837516fa095403182f31a060b6454c8c090087000c61a803714ea09c4137804280c7000c61a8b7d04aa32041118cbf171a018c449808300d2328c23b8bf7012e34140ba82ee812f00640018c35006a1af435d85dd0b1e16bc0f08cfc8107000c61a8c8104460de41b78c5d063e34142c285d9034a3402034c0030d760d9c35c83750e8216d4178867480872ee414b8cfc8077000c113821b183d00ce514875e805f089c1078c5c8003061c019803701160174001804300d2000403f8c3518722d84615811b0466018c01d802f1b55000600180830112089c53d824f012e1ef43dd9069214212e400080351e0a2dc204bc227012e32dc2e18406812f089c07084070d060c4c667408399b633f45be8cbf0236167c112841d021901a631c8b668087000c02182970c7201a403f8c3516c230ac5cf8c3d046615a2034c26f17722ecc5ab8baf023615f2021c003008601a408d8083187233f42be8cc2810701a408d804100a2000c1388c35185608cc0318daa80d3000c5b082711701010e3e98cde8083000c02080b918710106138826f177900de001837906ce0a0c14b87b48067022c0018037186a336c65185a5006609a40208b7d0852046c112810d197d01061bc836700060a0c1348c350b4a010c0348c5d041e4274398876d030a33ac5fb842502a500ce04580371946336c019808b006e010402e8097000630d41128b7d041e31740c28bf700ea06f4651837906de142c28c8ceb098212ac574826f054e2ee4587863901060a8a04bc08b006e328c0018c350b4a010c02086bd0d76142c35c851919d6025c3128457179e1dbc37a81cb05a619d468184bf09520b4c35d86b90cf62d3432f8d02812f022c6758003186a1694021850b0d7214642d7922f1a0644d43b786f5240e072a01bc04100ba000c35e86b9006e01fc64d80430b4a089c31c8ce10b7e025c5518ef50f821ef422b904b20d2189406881cb0b5e129c9038ce2812f000c03f82271936010c13484b920d21ef45518ef4806f061c01b4083803201141ba8519015a4c0a01bc05d0082020c2138037012e18e45c2409780062d8411380430b2e1af435c85bf1dea1f043de8457209641a40688703039609a431285af0cc22e2201bc05d0082020c21380030a3a144c2858519006e046c11980970c7230f40bc91a4812f) (ReplayFast.packedGroup 6 0x1200bc03b0b0616343494005803e048401d88390666218c1ce81c1037632346478eef030a0b4c01484a702923e041788e6f0726001441287150f2a005c1388bf0802f126c25384cb0af6005c42e84fb0a9a14c420784c123461482014c8630af6163442786730615007e090803b10720ccc2c1801f0052163442b86970d1207640b981791039076601d8839066604842c1858d0d2e215c3448f8d077e064c11986e2830b15ec2c6867510660cb47c4412190c600ec41c83850242215c531912b0eb904860be88630076061442e852903b220e40e081bb06a2208c09086570cba213c0a482f907260acc4124121870a048496e418590c615340c2852d2362213a0c2c54d0076218c2c1857b0b1a07640c282c30ce506161a88823037a07040dd831b109e197415982e9104a061478641d9807620e44318385106640fc090c7e90df6298a01dc57b037a06fc2c681bb0242215c0b4803b0cea20cc19681d90696208c15982ad05720dfc174882510561fdc1db829d053e047431c828683b3218c0ec881d0242215c0b4803b10660f1442e81bd038243cc41582b1075100ee0de81c103760d1486b835f00750f16294831f870a0ce4373903e83b306f40e088ed0696069c41182b90fed048643181bd0382048440e88ed035605841dc834510ba0c9c419852909de1dd2090c121068a1a6c4194137a0921a62090c4cb03b205342a483a110c60e14090883306720c7a090c8630af616340dd8121109e19cc29684990f3e197427582f70fc604dc2594121838206ec0a482f106be0e4c41282a9024220aa185c65d1f11076e0ed834b07960f140ed881d1072215c1a8830b10650f2e1e581da879b2d746df91f687970d2c0be85830b1a1a4c27043c584d6069c3fb43b589ea05921d4c1af0fed0d76294855a81e706f40df83bb01e50d6e2a186d885b7394475f82db1d1d0d1e29a830f8dba3842135c02504d620fa161c69322590a2e6a4875c83b70b0c0ed87f704d70adc4124121837a06fc09041db804a20fa0bcc14f1d4900960bc834f004a16341d885830d26076c1d981bd04d60c3c145865b11010c3e0de81bb110e1a1c19a8f35041e3bba145c2a705560a2a163c107090109ae9098179037600941af81c122f9076e0bc802507620d7c0e081bb114e076c445834d05e2060490941db87620ecc15388b682f300941da881d004a06b42a5818b07620e6c2c1858d0376076c34983c5036209ac163830f196205e4401430f85821c84392835d0fe63a0445842c7914e0aac406426b914a0aac40541db804a0ecc45188b507620ecc45b85830b1a06ec3498687065e076c0e2888706a605e20edc3c51ddd070e14a82931c3905e63438387065e0b1c1358eee804b05e41ad81c3035a076c2bd858d0d7219d400b8025019a20cc1968ce302322f0a0edc57b0b1a1ae433a81bb061e202c61f80011a4a07141e781db0ffd070e1ad857b0b1a05e435c86750386349437081bb06b615ec2c681790d7219d40e18c3f037a319c10788811166000445288b10a52150c2f8903f252a1f741a390131d92229a1adc17906ce1ae40e081bb069e00ee1788149247900be0de81bb007600bc61a4179837e07040bc839106b50dfe0de81bb0e7505e6412837f02f206fc00f81c106fa0ea402f4179879a0dfc0bc83a9037609cc3e443a9802e009409180cc86ff05e41bf83cb2426208c1c683cb24260f7c00b802507510f7e2bd858d0cea06f40dd888103860ba21d4c273075206b406643a9837a06ec1388787042e36ca1cfcd5904323b7a1bfc1bf03820d6e1be81ad06b508260de81bb1aa105e6003903502f20822174c2e90cb103ce079829c86e706f40dd87c4865b197c4314209871a0dcc1e583cd06fe0e7c0d681bb100605ec0e28209101a0cb4778439f86e60f2c0dd81bd043a06fc4358637053e06b4403437f835a202a1b9c373051602743fb4373837a06ec1b9828b835a1ffa0bcc007206a0a2c0bc43738796092a0bcc37f02f20dca1bfc1bd03761ba21b9c1bd037e22041558121110d0a2e145817910450a2e14583cb25290a2e1c6837f03760dcc08c807f04de06c40d4828a86e7005c0128109019a09240de81c10376028c3a881b102f606041b9885d091e21121b9c1bd037601fc6e18dc71b5e0dcc6d4428b916622c4145886c86e70b5c460435b802e007c01280cd00bd0d5e0df81c1071e071c9a5837c861f206c32f880a85d308941078d6685bf0e3c00b81bf037600942c481c685870274909423383562072104c1bd038216820edc5f1252907662c181bd0b1a1a4419141c3914a197c459417f86be0c720bcc2b5037a06fc15c82af1152228c1d98120827302640e7824a815319bc0e1407b83ea41d2020c8891266350408a8d9e806f01ec22880370766353c12d838d06e6479c0d283d100820bd417881cd0c7602a486181bb04120c4487686270a2a146c0c6897d13362dec8da814d09ca269203dc0370766096c1c69035204605e409c81d902f20ecc01b825b071a32f40208d4f07a20a0417b85af02fe047c31c81a50db601ea0bfc2a302fe0a7209cd01103b6013c09c41d982f20ecc12d838d197a00dc81a83d10dc230540a9815b21ce047c4864179806e409c1d9902304b60e34815828303b205e411680fd24d105e61c6825b05060ecc01b87690b66))) (q (q (ReplayFast.packedGroup 6 0xf641eb818b1dc504de2948137207d08f621e8fc883d707ac18641f7847a07dc42383c7061e0b0c5eb83c485870f1c18782c307890cb61e982d485870f1c21c81ab03ee21e427b82c3065a21fa21cc54f0aca07dc00083d5078e06ac43d84f108450f1e187884b0a9e07dc2998bd70dba00041e383d510a213dc1618864878f0e841e3885887ab112c397849b0322063c1ea816723610f56068802507f613021e9c3d519710dfe16a837f01e2172a196c44b0a66185c36e92831daa1b2c02887b2861f0cb421c8531061d0f1e27883c6865b06ac0fb83d307b20f5c432852f103e0cb4423818b0a96122c3a487990e421e042304439835610e424c885088c32d740858460893307dc27b8846887321440fb8847035e207c29583d307b20f541eb818b0a961d5c3a4877d0f121fbc2588bad0d3a10e424587f8889f3434913442387460f1e1ec83d50a8e1a1493191be878b06ac43a41f783ee06ac40f439f825a47c430684a1094618ec21f816d07ee03ea1b3c6570d8a17f4627432d835e1fe20fbc34703ed0ba68b4922683ef0ba4432854b047a07dc19685231c2107de17488650a9608f42b2856303ee0ba4432854b047a0cb42b181af10ca08f429788590ff2212c34282b1105a2bb406c8d0883ef0cb4297852d109621440fb849b07de395c0ba81810292137c1e2844886ab405c392875d0fe6490435391dc865b062c1ec83d70eae1d243ee87ef113e1a7c5d642e985d22192193c3011e750ba611e82c310a2084c2a5823d07a60f54174852f10960fbc7c8431b889e0342174c18b07b20f5c3a587e7113e40fc32b8859063620d2161c3d307b2197429690a50f3d088e34483a7029e1c8a109c54903160f641ea868509aa1e3c1098222847b06c4420421384261e4c3ac4237871a4322119c1d10bda0952114c25b06c20b2c1429033009e0092113c4231305089680b9013064d088e1eb83d90e91084e27f84fd0d0a1352107c94721ad0826294901f1d01080e1d183850d4214a41e186a70d5a3e1c50c41ed8c36410a0f1c5270681078626884cd1d35076e345848683af153c8b141c79d363a942668e9e80cf0a4403381ec800b00140f14019800a0062049c005012500e60028038810f001404340c1800a03020e0c005047906fe0028236837b001432741bb800a08a20c2c005042505b6002820282a700140f04147800a075a07dc00501f50436002816c81e700140a940e1800a2fe2068c005028d02e6002810c811300140704085800a034201dc005017100be0028088805b00140424025805a00162598025035a001401788c2800b03cc01281bd03b606ec002821d007608342c1857b0b1a070417882f3029219cc2f986df0dba027c46888d509ea0822079c35f06ce08cc0de81db0376001410e803b037e18ec14f84a8805f00940de81db0376001410e820d0b0615ec2f9809f06760b0a012c49903b600940e34005800a06ec0df803b01e618f48088185005e12cc0ed81c791520ad440841858b0615ec00281db041a03cc2f9809f030a06bc01d863d005e00ec25988d509ea1b8c80c88d0830b08240ed40f3896600bc00283451192160c2c686930d0e03cc0ed81bd041e089c7a740f383b606f40dd8f1f04363b72002c1db005e12cc00282a711760ad4134822301e621c4106832d06a900be01d81db004a0e3c0c281c70c7a00ba0c2c03b078e08ca0bccc990a2e366201dc03b02f2061411185830af6076c10682e90be6027c0ed81bd073e083c1128d68873f076c0de81bb073d088e01281db10220acc401403b894e076c0de81bb007612fc10b82231dbd12fe0ed81bd03763bc41078f368973085c1118d4a896712cc0ed44a983b612a4259c2b3000912a60ed88bb054e001201dc32903b608342c1857b000a0ba415982b5054e17842f988d9102222ec1c580f310e200ec5d687ef0fe2406c37c8fb923d21ac446888cf0cae312c254432d876e0cb20edc8230932076a254c65f1185129e012849984d2001224acf870eb112460e88c1080a72f1402984c480cb04a403286e489070b2c9004477893a2982233c5a90b4e1b2a18bc3490d2909f613e8279062d108e4c98bcd13191026828847083c70edc12d829d03fe1ae41cb81e30172063c93b41e3872e1ae41db825b08a241ec0f14407867201ea1f6c62720c909ee001827a87d3063482d40e38006038a1e0c00307810f9e298849487bf14c470843cd871e4932073c39501cd0f2e29d861c878b16a487b41cb86d6072a1d4c60f18f50e961d287d680af294402b423d840608f21bcc3971905072e1bc81ca86ff382416a4373893604b21abd149066342143ac42dfa4de1d7203dc76b0ab5007e0649144800b007c16f801f00f6071c1cb8005107d01ee00f807b107d0c2e35c92ae85bf06b416f424d8c6a093203dc6190009007e0de80251152076c440807b055a200c45180f310da0c2c196801f076e0cc4453401f803e4902196c1bd037e0a7c14e86270f850c9e5d88b5c86170e0c41242e9837a0dcc10782271ea10b0e0de81bb04d71e1c10782251ab508ce1ab802483b30e5c46b418584d605e61cb8619038d0486059815a80f7223415c82b5115100ee0de81c10cfe1a1c34288c911a605a41db832680530d0c03d401f8eba405c80983cc802f0e1463b86c2800b00ec41c80170d0e) (ReplayFast.packedGroup 6 0x476c25081a1053240e22d0cb970a7e12c43d29013001227f4158921d1432270433f82c5077205bc8b04583856227243cf89ce8963002425893130a7e40bc0fb866d0cce18c40e044b1896229ac0fb863505622722258d34f091a29ac502449789f2280a236c52913f10f5e29289f28013155c0d983d9001108ee2f6863e801341fc004861b089615440c6823b03ee18b431881630c0e13842838519037a0fc4236423b801212a498983d70b7a2a1c11d43d7801212a433b889d0aae1b8c1eb85cb092e27ba1ebc5570dc619dc1eb84b11ffa198432f8a1089631a841588af8892f123c7f843d789f213d4307434186c24812004c557001206ca182c551259e15ac18285828327013c86f40098012064c1a081630c0e0e7c283870a8683240c543853f171e1ec437d815511fd064e00481930e16141c30341938326058c1cf4193913a064c59c858d0abe1e9c3c589d3167214fc4f989c313de27c4330865507c612c433f84972201064e44e8193125a03d415889be83270ac469640098aae06cc29f80090b7a1d7c3d385430b4216942ad4009868218ac1eb840f0326132c7e981630c0e002476143d787ae123427a8a0487af103c0c984cb1f8e058c3038eb9001313848f884a118fe00221a0c62b0cee0d042e5858d1fe10d0644e862b161a3f9429f8b4509f240942ff8b0306820f5a315c5570dc513ce2c689ef09e63f92312c48d0a0518764a989510c3a245a310c90711ee241430ec48907aa4182307c2b1161d182e1578aae8683150c98987610eb615741a093288b9f2d7487091f68b7b406c2de85cf121d180633088fe89c70d7c1414009801201b427145ff8a862c0c517458f8b1e030c01245f786a230a22f0cf4106023db22e7c955113d08666b682191e5517362a287008b972d04590865d1639171e168857f22e117061d187a5208a1ec22dfc91f179a245a2dec96712d62f344a745a589ea080c4b345a38a0e1f7a2d0ca6b12f516762ea84468b371884307802c8b1f163c01245998a5214944bd4597894240e22c7c0ab234d16362478b368b1705a405045898af604b2195c381065515ee0b3857a8b0f186481945858702101a185c2cb0615077e18381df05d1160e270867f15da0364306458189ea296a2bec917041224622bdc15f004915e633085739d021a1c19786b28ad743f40b391f08acb158c147831b07221864386856b0ad21594819924d110607622b4c3b1257115962b28569121515ae2b2828f0636158c1c8890b250a4a1c1d98569931e272c99891a88acb06a418d4563851e1b7c18d45538756037c27a924a8a9337940858e3a8a5f07d41a592a08a5b46ac863431b851e0d1c2a941858896192c0c241799c2a32640bc8d3506350fa6162834507d225e40b083b919d223b2007c2fb001d12de2938a06851f2854485828f096e06c42a445138d0e2cc225bc28f0362242c28989f5057212dc4d2898f253e152c24c89e88a2714bc48544b783560a3e509890b0aa612dc28981a9051e26e408982b5131e2694576927f2661144e4dc82ab139512de50985531216144c01b81a9096e123429645138aa6242c28989a5055e272a289c35303520e3c4c789cb0a26037c57681cd0cfe4cc41d882c5200644fa2a9c553036515862a584988aa7242c297889d0a9327d415b89b88a5f27d415889ca842717b41099230851f0a3c0d48543131e26e442a84be8a5b096c1c78a070c3607b414280cb0c6a14ae0a88bcb03e512de294898f155612da28fc5290aba41248f445138a52272c4c789db0e3e0b62286c68715b9142e1c584b28a07151437e82d880c30734030443b87c210ea275c6bb20f502260e6901080cb0224032400f8112003a26ac0890f35131e04486ea87772f448e9906681ff0eec0c6861b0726096c60a8769197a1eb406580f31a9e03fa260c61b1c290d9e1b386c2897f02241c583af0a52157438e87a50f4e404c80d8bad033e1b1432385c70b36180431544b7a07e276a114c10d045112ce7dc9049076912a630c8555031a40bc29d844b1daa192c2da816d22d90d763ae87a50fba0f0c1ae86ad25b9077e3f980d90e4a2d72029c1df0fca014a253c2c506862a4224cc3851d924034531446184b60edc8139199197a1eb4100810c88730e44211c6df069e493201bc34f006d0f6624d8606861f2eb433f8721215e05348fb830f16b90f5e35383c287ab126c5dd43d38896425a1e3c69f0d850f1629b83d483ef112c9134089811207dc42f432da0260ba2109c09909d20244012419d89a23e62044c19d0a4a214410984f9108e14a44328527109613bc0448858833b084c27c84f509de211c4288859093604b4303814d02be05a40b3881f107615141d38177033a1424229922907ea00920cec18b0aa20f641eb847f01b2140c0ce4177893604b40b381690aa2136c0bb80d10882111c0c88453168e12da00cc49b169e112c6cc8019212d021e04384e0861f189c06c917885d31b6436b86270cfe0ba2186c6570b6d0b0e16a844b0d76000464c808507de485a109c21310b207dc42f82c30a4e1494294884b10a2219435c832c85870b0c42081f710be150c1ec83d71dc6062c18742c383ee217c2a182c3103e0c343fc82b70562209c44e882c861b07dc42f854305860c32109c4231082084c187c1a9103d0c360d3881e8587)) (q (ReplayFast.packedGroup 6 0xe3c141820b028e177c2bd826703f23c3a110c00922a60102041c2010105082e00a81cf0b8d064e12d838f032507f6003880f022317f40884143859a080411441358cc229ba034c49b00d2440a090c5a724d903fe1b881350155033e2ca8f6c8083002402080cf00e20132067c647008101362a8838f035215ac31c923680830024020804d0aae033c09080ff0c7615440d4856a81ff0f3c22190510285033e0048041009a155c36f8121019e123407f8d0d03ed03fe55f8a9b1516480c2a183ad065a1f72067c55702421b7c07f404180121b7c067848f0aae0024026804100ce04842a8838f079e06a498a899f03fa050c6b191b9265907f631e863b24e6458c87140cf8aae0024026804100ce04842a883cf0352033c10c871900f243f20b5c577207501063238040819f150c51080ce81ff28840d48543019f15743d3901b019e480c5498503144d033e5418503143901062ab812100121b7c000804d008203fc24780cf247e0f3c2a883111ac6050c568910f02d209f427240cf925628845448ab920ca0eb406785430c4e3b3a07fd23f00120f3c09780ff0d5e317a097ce21021e35b207fcd8d021e38f2033c1a923a1015e14883010576019a026c5b300120e3c1e4804d00ae01c40d4817b217a43ac407902b050608e432780e982e204b2041c68f0645015e0268009079216cc1c7855700ae126c0d48233024229e404180e582d204b2041c551257e4c5424d8001078a3274200880f025a05d48d080830989015e02680090b660e3c02b81a90aa2186c91b85e10c76458a05ac4a10d25015e53c804d00120f242d9838f03523274407823300ae05a407285e104a6426491b81fd01d1015e0048557071e16cc1e4804d0352327440786df024214f42a893150002015c2bd91a1016a1692074c4eb0219039631e85e904160a22058c0c72055015e1198121025a03fc0b885e90bc24262026c0b10146000402b80b1009a0264048858f031e0b5202bc0b1009a00242d9805701460e3c0bd849b079202640c080e90a0a0392074c099225a1a34347810d0c5608e48714057816201342d980a3013202440bd81810b42015c20080e88107020c326407380e646c2058c04d00120f242d9838f0162088430d8233252605ac097868d0d1e082c01682890752030c31d81892466034211bc5510789088600485b3009a02c4110849b0082030c2c440b1809a02c40e8c16906e502c600485b3016217c40e840b18b6600240008041247e02c2110c011039e088499a824a84170dc412f832103f71a3401641d184160882097c32306420b2c0fd858e819f406c8d740b1864a094c058857f20b902c61e4838f252e088461290dd019e09e401192ba809b00241e485b3071e1b7c026861b252602c4061857b025e0744048848283a3155c004861b252602c4061857b0dbe08cc0c48121051a19dc0a5868d08d104be30d9293018615ec09780910302163c2d0920100ae0b3c146412fa526030c2bd8189025e43fc0e68c250f5e0bbc27040b180820a1c23880a31a21013600486df079216cc2ab864b0bde013402280a325224374000913b04ba02c411b8677183a147431c863b03a216ea026c04d0c7a0a0411045ef8c96002419286df0b66155c2f78045014605ec94880010b4202c402b851d8aa2307428e84a102d917be004864b079216cc32d85ef0cb1196e19285a1031204e45ce915e8cb3000400486df0b660e3c2ab815f064a1544090865921ba02ac0b8851c8cb348fc94b464f86461a3c315464b8082191e0bd860c8c57015c18e82cd038104be065858f0b42092c0018279025d17be220844700a217bc20244838302120c2c7404d871e05a40c4804d22ca438c01181cd0295183e2a88b4f08fe114c948406980d2130a28ec53d019e437477c4193a086064c1424219843208bc28e4607993a4c548de459b8d76166c3d645ff80962a3a2f0c07900e2094a2efc25b071e46ec82145bd83520022105c2530aa22d3c2229007093646c410591028b670f3c004412f831e04ba2d2c1710a41168687484e08b1b0eb40e1c1c30e39147610b8d5e89e70a242d98282834313ac2cd41718a324a941be41538a3a489a07fc4a1254a41c401640578bda4aa2004c55703660f642ab81b301fe015c4b384f50cd600240a9921d12b5015e2ab81b300ae05c4389931301fe00240a984f3091e068459c891a89e7015c00480ff03422ce47f241718aae06cc02b800901fe068427989f280af015c2ab8b8a80af00242ab8a73001202cc2a8808f01fe155c37181710a7e015c4a28967075a13d490e820712b6189c0a9856a82e318642259283205e3b5406580c301261eca02bc55700121b8c30c80b301fe06cc0c0818702f6054c0d083fd117e2ce42c680571d6a17840b88f9c815314e40544171965e2cb41f18b2a82d705c40b5858e8b070e4c0e6834322250a362a8816d22c506ee0a48da281ff155c00481bb036603fc14681a10cfe19ac5438486851b155c14681b287fb0e4c62d43b992ba12244af405787fa16d402b428d82c613820ddc3d9036503fe2ab80ff036505be2a8828c81ff0f6407f415396e606ec1c982c5077205bc9008153068a177a258c4f5142103fe2ab81b30b4212c43d3901b001203fc25485828b43155c0d980090b4206865cb81630bee181c30691f109c2) (q (ReplayFast.packedGroup 6 0x17d20aac28302a90f1e0e0816d158d05560aa89f6874b027493842cb8192461213ed28302da483c060417f86c205fa0a0c2cb0282470a12fc3fb08dd089619c83a482ab0f1c0aa822480c7309412f866700c508964ee89cd079a1864112827d0e1908964918a0f044a27ac72e8687175a1fc43c886f909ae284c30c83cf0cae19b433386b102da13221e7c923141e18640888509079e280427b86b50bc61d944d343cf813e113a112c2c5068a18641e7866d0cce07040b6863f0bd208921e7cbe9044905561e681551399089615689a682ab0554112875c878f0a0c1e342df85be0f0a1e3c3c713990f360d38990878f0aa44dd43c581e200921e0c08d00490ee609f814500490ea61a5927a816307341a880b084bb09748f243a5867a2a7a1cdc2a913990e2632f838909290dbe3e791be86db14c4261436987261182013c54b07421a1c1998aed23ba03643f887f505421d3437d81e9004e0c221b1ca51210619121aec0b92099091636f8244869b478c0aa430b84b60edc185423f938e0aa44da402f872214e48ff86cf0c221824332823f005d0a36130828c865b0dc41b182f4864347a44874311974246cc51c430f97422612182c6850ca90bae1c283a30a861a84101835d0ebe404c80d83c714310a2e1458a62820b041439342e78076070a171c48d0a3d0b561a6924c859f18cc56142bb8c6a499a146c3b7219101860018060850703dc3934245872249341d9825b0e1a076430c8283246a091432242838c322912002c005023e070a140cf231d0109f630f866702da190213cc489091a24f211fc16d047d011e293804684cb02ec4bf423f8bce190a11dd013202e154417190af175a145c5db423991fa02ec4d541fd8c2a08ea0f9c3b70a5d07b627382ea839f1aec23b41c3872e161a0c9c0090ac900a61db802882ef04240fe41538b5e08fa0a1c92313ad04461cb86190da50436086855a820714a4081410d844a1e92081c38500f502de3f7830e80d3149c4e340478a3e47a4302850108c5010622a8264803b2efc222400980120074023804080c3096c0a14047871e096c30d828503da032c31a9153028e07cc31f8103031e0f02020c009003a0ecc12d838f0082011c1a4816909d6020c026c10d0326454a023c009003a010431a815321cd0106003811108a100760048041071e011c2b4801d069e05241e8836905ea05bc3348ee520721754321401d803a00241c780470ad2154402081a9093608e409691030ad6059c00c81770bb23b9426187d12132181a00ec04109360024023827906a64a1c0fc801d0292018200ec04106de0db416a839b093600241c780470ad209e400e81a90a861bcc335861d009a070c2ae80d90f4e173480d81ce809b33041dc84f9041225d2023c55100120104034834f011e02cc039804701560094026860f016d01a600e80090352150c02085510cd601a400083c50c4101a6379849b025a059c0bb804d0fa201a211cc01d001206a42a180410de615443358001078a187411c83d50afa248211cc7a50fba157411c83b9074a24aa0fcc0a30be207e213cc551258e04b20e1c5430aba070c3d3901b047325349018940839f245c9018920808300241c7827900820d3c1e8839b003a06a42b4866b060a099c9224041803a00241c782790ad20104377870d250208e41b581cf254508e61e8817d0b45073e1c785690c3205c4389866b06a64a1c906837906d62a1c66081cf0512437c192905d0b1a23f2020c01d001206a42a1838f04f215a433583050ab61e943d39013203608e45d686870081015e10b805684f300240d4801d11ee0ebc00481a9003a1b7c2cc830504cf4c041038b592496053435240478092011a11cc5bf1241031e5e48ff2808f011c06386da8417151425940e980961012033ce7b043e3982020c22512850076004804100ce03a4105801d079a05f41c7856909c21dc411c81f2803b0f341d9825b071e439c17385db22ba166c01b856924d2138400e865124920df2074c067001207f402083cd0766096c1c780370ad205f4074420b8012019c020838f24f9019e0338009071e082c0d4826700e2186c91b420b80ce0104004838f0b7a186c1058645246e49442b4807704f20a34250812c84f315442bb85ab207247f4863408b843e022a133cb4f00cd094e2a8856a80cf00240d4855100ce15aa125cd97022a37da05ac0b509c108a62f6802c80cf092c0208009071e06a498a822904a6019c03890bd21d648dc2798637087e10140bd837284a7002412581a9262a0e3c1298447088218dc2f58405246e059c1b942538012010412582290352094c2e985f3193a0482129c0090082092c114838f0ad2449c0d493150c8a447411c8d630462267a114c38f0ad2449c0d4931506a60f441b590df051218dc0fc817b0451092e323820a847305f4114c4e10b2e04b2105c041041508861d884ea8417390408d81131a8d05c682686cd0a72486a020c009071e010412d803702e207b430d80cb050a14ac31a804083f30d4c129414383fe050c093837c82e3002402083b304b60e3c0fe8171069205a42758083044204340c94171801201040fe8221032618e40a9c3b304b60e3c0a9837d02e214249134171871e00dc12d83b302e21544290847903e607e486f80150ca2136a0fcc10301fa154401b83b304b6) (ReplayFast.packedGroup 6 0x14761df84ea8a27195c709450985720adc4ca426584ca4bf45184047891a011a26ac4d5069e13aa280c3a7029e088c27f930089e745c42eb844689ab135427542cf859e45c2275c557020a06ca26ac557020a41b426a43b98dc61902146c2c519e20ee40c8828c89ab02cc92644c9876e0b140508cf121e6080418a8ee121a2192400181d3824e074a260c99b06662672014c985005225f224ac4a71329120e8bf82cf8bba1382151c44b1931098e20e8fc8839f141c8e641cb9d6a134c7de4097871a0b3c131808503960a74151862f012e19c40ea926483970dc40e781ca84c70e3431d8f5305420dc413185d7265600b21e0c34324f50c867d784d31d550b5680d8205033e48744d740b5816a137212fc38d05a9030629b844b01e203bc060825f00490966292830481f70324260403b81f600ec133808704b206b43db890b096e263c3128a0684b306b414740fb807603ec0d68258804326bc01089b684b3021c133825907820024293862511f6002429385510c4a0eac2a28321202e404c0cc8bad029a19fc89681de86431f7419043c184b2035c2938625063b0eac48484f52602195490e814d0cfe03544804259835a002412c40b7a03602da12cc8f7055625fa07dc03b035a099c07d803b220a096429f89070aa6281212cc4770f6e00241d5854503be080c48941df921e242428588fa807b0e2c01e40fb8076099c04380fa821b02541e040fb835a262c00480fb08ee4b3c15584e481f71edc13e849480c70e2c259898c807700ec133808701f6077c031852704b2149c17489230a8a367408642e9855226e2031c5270636018c1758a7080c70aa451a8063055a288a0efc03b13e903ee01d831b01f6099c59e84b703be0bac5a841df85522bbc03182ad157900ee01d854504ce0eac0ef42038e4a1fcc17441b989f227ba095c3d50f4902262a2810c807703ec04382670256022401d8a6905d502264c9803b89920e540478ff90c3200ec18e8089051104ae043898681f7080c09580fb037109661758a148373285424182ea81f70c6c1ca80fb24b219b43339283016605b408e84808257080c4fa403d84b20eac2a2818b0ab64c0490e8b59040e00f43d286830d0218a4301870509aa04ac0dc420384ce080c1d58545169e07dc06c8627202a066a101c0870406099a140c3db0325080e101831b14ba0ab41548a23050228d2101c477040509f629489928407261c047827d04060aa4272427d832606ec1ed420384fa261c2a1847f0ab61ec415486fb040628da272c4f514651326004892884fb1324047839524b2199c336827d0012245226bc5251319132630b901914b6160429284958ab2189c0fb44838a52285223fc5290a4a29ba229c4f513e50dfe24d8551013e11041fa858908a603bc23f437b85860dec1bf41bb813e2d3c22080f101de06ea23bc2c306f608da234c5270201099e03489be83770fcc012406984ce06b40438069130214a40dd846383260cc619886988377021c03482671356260423189810a8a14a435f88fd05c6271c23486990ab60a3c0dd8d2c88d30e3429487a50f4e404c80d819f0cae1fac8e789c088c726ac2a2838b09662722230c4ef051d099e034852905d6270a034c08700d226044e7826701ae13d44e4426781ae113c2a2855b0f4a405c1d7921d16b242bc33f814d01aa2702034c08700d2099c23084ef09ea2c548828b1288c3118427789ca88c313d405489c884cf291c27784f5148602a45204069810e099c23089cf08c601a41cf844e88c7118c1d081011395118e58484630f4a1a640f68527160e0e7c5824463a0261d62230ca3b148e290c1d181010a4e149451f839f1481099e0438981139e270c1d080a904ce113e29289c887f705a434784e0867f032409242dd870a12ca07dc395220d021e07d80870352270a07dc0fb010e06a44e942d18ca60b420e7c1d5263903ee0d380fa830b1a1428940fb810e03ea080c4ef089d03ee0d489030a8603ec4f88527091a4c94004833f13e903ee07d8009095227d434284ef05ba27e207dc18d1362155407d818513f103ee2258555075a0634294838b088627cc08082c3039e27d407d91bf07f61fbc85d911888ab19744d144438a8612ca19fc4ef067e46ca07dc0fb21a90fe60e79162803300641b94087834e021a1f4c33316310c16277830487b7032430d8cd1003d0e7e1ca839e839f18c422581cf02da02141fc91188503073400f416386660a02043c08702c623f21cfc66f24b1058e043816307b6064c2548069073d0f6e1df932482c7021c0b189ce810f0ac4043866b055224dc0c9839f89de0f6a0edc52913bd058e29482ea810f0ac42218163077e002435c84a90c320fa418d866b077e240404381da82c719ac1df82a9124a0d440438487243a19fc3878938810f021c277831a810f0e540548163150e04b48f8839f0a0e021a227c68516b10fa62c183e8888b0adc4db41858a760e54883928324b202cc0c2804521f1110e158890f0cd60baa204cba1135d0506064861b0812007a01cc039028203021ccc015002205ca1bec39906f90f3e6c68a59083e360a1e6cb251f150c760628c94806300c418e41bf86d60dc41a5831c82ab06b40aa40ab811a1102044cb83015500ee30c808f007603c490787d10c5a18c40df40638c32022404e835100c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1a402e807d97422782034cba113a1017619582b7120100f65d0900d06550086247848912390036154898680070b4c0018087001a008413e805c801b003429380a100420b4c0018087073e262a006c2d3000600ec27780a105a6039c010800300761504043800d0ab500861698003007613bc01e807d00420b4c001806908da0aa4111403d85a6000c034807d0042025c15489f9107a00f204bc9bd0d4226c203ec2d3000600ec27782d30042000c034807d035a088c155866a80fb06b41698003007601a41d59301029a0e3405084cb012e1fac06a8e590b59008616980a10166039c00180690076132c03e82a9004226ba059c0d701430b4c001803b0a82021c05080b3131a25fc28589928167028498980b281430b4c001803b010e0284034810384b22632050c2d3000601a405080b30a4a0f5c15489b681db037c91c40b385a6000c01d804700d102860d680a10f6e14fa050c2d3000601a401d84cb1b3a2bf418e409787564c0457e814f1201017601d830500d1011e1d58100801b1e9480983108007000c0068105008e25fc1c1805d04fa0bac4c9405d81ce0a2c4c240478006041402381ad130d011e0018105008e08dc1478987000600340a4810504fa264c27786851d120c3402e4047801a11dc082800d000625fc054899311ee262c1328046810727b40108a1480070a0c001407d93c200844fa402986a20b140fa84e919e24adc01280ed04c2252a001c23700520a3c001807d0a52129c8da89ec80fb08dc03e4029820a155c0d980030166003424d8351046e05241c683b3249a00a429185292636130c4f686870cd22bb406c809680530e34006849b0052020c00183510a8a05242ad8103071602843ee819f0d8a195c2fe917305ea131439981d5059241ac0798c628207000c0068351046e15140a483af040642bc0a681890146125a050c3d50019020e11b822300fb00a403e8699051d01f6882800c805308dc3d2901300521d64147402982560032010c4ef0a0100360068021020a01f421c8a2d0746135c272921d020228ac0418a3480430034179800d136e14941d78b590202008433f858b1371003603e8105001a135c07581050872261c1c1848705160acc33f802881070e541a286b9051a0c5433382c521a23b8467883b702d2020c0e9400d81420e0c2a2807d072a1ae408184f506aa0a2c80589e7029a0d1414684a70019040e050838302060a2c4f384a70566268a081c0a107420e0c2a2852502ca47bc03d93010f4a0364194814d16b249bc080860d2661028603e843907ae0282006c00d0311028622983af16b24874980867f13c2053405040b3876e0dc203ec0b300fa4c4c08188fb035a0bac4d84103937a02ce03e81050166040c4c988f7035a1a844c34103816601f4989820503be06b41c58545020612cc4f941038a8a156c3d3901b07161b140cf87a5202e062c1d091ef0206402c159826d01b2053422a870507820bfc29541df8a8a01f40ef42058a8a156c3d886fb0f4a405c48781ad13f20e0c8f7900b056603640a689a90782298c4f640b38166041496b80b300fa4c4c08284f5123e06b41758a5a8167151403e931303be12c40d682eb08a501f60848205021201f42ab89fd01661b8c15d40b393fa028c059825e840b000c16e834f0a8a4c4c2ad87a520261e9c1d98759051e0dc410282d5239e14aa1b8c1f505310d3e082897f132626341c5844285bb4c4c16e85450ab61e9c80d834f056e11fc4fc434f8a8a26c498289bd096626da16ec1050a8626344c982dd130d0bce27a89b68007000c11bc395020a108c83f400d858a0d141794003846e000c26a8375051e023c1a784f9001a25d21a7c07d0292147411b8375051e240c1a78e130cae04141b888f70cd6067c1ea87dc86eb13bc001423780fa052400184d506e20e9c2a284eb071a0d3c9878e131e22195c1ba84ef051e08dc0068496846f14a4171819f0fce1d6c2ae848f046e00344fd43a780fa000c26a810520fe0e341a7930f09de13e4147800d13110dc603e800309aa13ac1c6834f261e13bc147800d2431088e29489bc80fb13540018461011e27f4006c5510136024c0a3847b0cfa034a001c00d0a3a041400188f71206243c0a4834f0cd615142ad87a720360dc447d40638a8a077a006c0030292147426a8105001a0e341a78f1106ea0b14031807d13da081427f931b044608dc147407d8a8a05241a785290ab61e9c80d807d06e3144c0cf407d8a5205241c6834f1e220b141b883b3135e0e9c92580d92311018e082827d09aa000c0a4851d001a0e341a78f11058a3a22006c14900fa11b4488854513f2156c3d387ab20361dfc4d8838b05c6067c36289f1133a195c2fe8c87001a27bc23a85e3091e10ea001c0630a8a1474989855b0f4a000c4fc834f07661324989820485e70a34788400380c61514989855b0f4e406c28e84d508fe000c1a7838d18424c4c1d3924b01b20bf41d983712311000e1d9834f071a1514989855b0f4e406c3d2851f033e195c29582c50b6e0bcc001828c8a5719744f3451f935e13261628e5e88ff26c40cf865d13e5018e26a851d00c60a3c0828911071a0d3c1d9817b03023c441b882c50592430c167829f20721382031c10508fe15042ad87a52026264c2a08105130e0e341a7817b03022e8426480631455) (ReplayFast.packedGroup 6 0x15142ae87a507aa08d414740978166003403186df005d020e0b2806301660074006800302f21edc4ef890f08ee0f4c147808303ce13bc1a482ab012e273c2fc89a8816f441414740b382ca00742a28063000602cc35f80b7120a275417189fb026e082a05bc0b30a521afc0b2801d0a8a018c02e8003016e1e9c80d903f01a102de2ae855b091e1224276820b120d02ce0b2801d001a02cc4828a0307221b7c3db80d313f6149c0ef820524fa0ad450d40b382ca007400680b3016e243c24b848f0abe1e9480b901305b2273c740927f13d902de006835300c6000c1c886df0f6e14e436791ff0cca02e42f491cb02a6190a059c165016e02cc48740b782ca000c0d280b7056a266205bc1a5091e018c29c800d07221b7c36786570f6e034c00e84f90abe092c3d287a9202e1be416c80b7132d069600686df00060e4447f84f903a502ce15a89a880a74d1c03f40218c4e069200ec021001a000c02983530be20072029c00300c6014c0e280b3001a01744c9820912fa26140e882028167017405941c580c60084006800307221b7c29c86cf23fe199405c85e7038a0d4c00ec0a3003a09520e2c165001a018c02e87b725fe034c36f823f0a720e4400191eb1b8207144be402180ba2624001805d02ca260c010827d046e264a010c00d02ca017436f87b701a64bfc0108dee846f40fc3f3806300ba09f43ad85430aba156c01084ed041711dc1474203838a263c34284ef1e320c5c04bc1c506763b9a031c063136e018c101820b0a8a000c4d680970769082e00687b702ca080c03180d309ea082c12588fa8417149447d8afd1355080e02e806312fd02de19d86b680c7018c006805d00062634101820b262627645088389207e02dc506420b8f6e14fc36f8391140a0ebc24688690d0e15a44f3420382ca018c48440ef816e0a3a031c203046e0e1c031820b00ba03ac13f40638406018c11b8525001a01744c9854509ea03bc1da423780ba000c11b838b0416260a11bc00313bd018e101816500ba018c47b40ef95fa03bc3d2420382ca096410184f5001a1edc06986df0a4a2bf412589c7047208da125c6df072228940c3824a8407059427a820284b3059400687b701a61b7c02e825925fa13d46fb425982ca017447b423f81a6000c48b92fd149208de2468dee83a723e495a81d281df273c077834924dd08163db86df13f602ec6fb42038006003447f86df072218042b9890106924a1447c92b5038a0cec77841df938a24b428141d584fe264a068c9df11fe27544188983091e03420e9c1c51e35067e187898e8337066c1398aca8337124c78a418d9eb63dfc2578e6882cb06b4006407980f213ca077ca110af227b2068c5450a0612fa060c42f03d902862a183a300f500e607780f1018203441f7849f20a90036006805d20fd0036050816513e2149c02e8987007203641d780f724960034229418b9fce3e7c22f8de682cb017405089870006274c01c80d916ba1c8480d816508da40fc4fc4165823e4a0a050c05d0aae06cc01c80d9014215141d0819b202e1d7407b86c90006062c4d6412b93da2f344f340a1807201744bf80f7025500e602e85570366059405080390e4e00360068543138627c41d58527020227d41bf83d503723c0a006c05d145a003451d403980ba02840b28727130e000c4d889c3075611dc4fa91b513c20404236861725061b1c01c8bbf054a0a9c4ce41658e4e02840c6837f02c90636393818d0142067c11f81d30552149c4d9848925a20a5417041d38a4e151413389c5070212242ae887d0b8219fc4e0926b0209067e393805d12fe00344c0419989f227520c6c0a10e4e11dc0b2c10505d2000c154869b13590416082826682570aa44c041178a4e262a082c69b1395028605089f309ea0284082854507ae156c3d29013202e0ebc85791f716b20534313867f22f246fc4fa410580ba261a050c105014214fc09582f30006045c4d6412b814214fc0958165022e13bc1838a0c82cb15140958165076904ae1d0854500062764095814d0332405c0cb412b800627640c6812b031506360f6860d13b504ae001818c81430e84050819f0a4a04ac80983a10a8a1a6c36c83ed1419067e0cf80a1074215142ad81d302560e842a290172026402c36b85cf09a2154450641d38a8a0ed40cfc0a102cb0e840b240a18a8a000c4ec8197202e404c05084e70b9e15444ed41978f4a0ed20c6c3830f621bec15989990752298c4e8410580ba03ac02e81050165062e154826682cb1ec437d86c882571d743644117874215142c2410580ba135c1c085430746101a050c3a10a8a000c4ec89ad0a4a05941c185c1022e01ec05087a48167000c4c140a184ce0ca493789d080bb06a405081a700ba0f6418d40a18352062c0508003020a12344eb869b13e1028605081a9034e062c00180b301ce04ac15b89f10a4e13bc34286551c96270a059c0b311fd028600189ad0d3602820c5c05d031a15541fc412b8d36065c03e41058006069c073c8ff0d36240a06bceb71fc603562678fc481670adc4e940a1835226c204bc42f137901a615b82b1159d017602e8069035227ca034c05d034e1114484405d834e017403481a9264a240a034c05d034e0efc992933280bb069c0d4805d172e0c6a02ec1a9034e000c0f687a50f62404c37d8e4b0812)) (q (ReplayFast.packedGroup 6 0xc4dd412b800627da08ec0031411045e0018a0e8223000c48641058006269a081c003139904060018b0a81f702d431891f081df08ac10f8eda81db3d3478e82111f0503ae056811d2521039e84580550775031e35d86bd005903064ca80bb134102e63718644816f000c05089f68167000c50040a980060e6a050c1af013e000c34d8a12813f000c4ee4087810e292c32e8a4e810f197c09a40838106031c5e48f830d4e4002041c6570f3a2f247fa86ad1f0901f631b91f080f7000c33b83cc80bb000c1128b1f06762ac2023c2b1067200ea01ec12f0226046c69e40378006255c19c8968805f00bc562865f153900be32e8661154100862a78520801b0e8c09e40098006056a002cb35000700bc0048003113a00240028003005e00dc83f4009805e00340418009004209140d481db0662260a010c0090106274c1d1802103b60402010c00913a60e8c041800d005e13bc08085230a4a03bc08889d9008e195c0b189d080130024277808280130014004802100f6020c2a0802f001a096c01e83b300ba14a42ad87a5202605645d081a913090176006802f0766020c0d4805c807b020c09b89f9007a27b203dc07b00420024017800d0352020c1db813700bb00bc12d890f132605643d281e30626282c05b8a02804300240768021001a0e5c04186190d3602e42b989e0808f0e5c29c80468043003400486f3001a0e5c0048539005e0084023d02f07961994079804680430084041869b010600bc4f881e30f4a404c7258759130d008607380828013002498985430ab61e9c80d87a520260084740812a80430024989802f001a020c01083810746028410383370c4e4a7404f4021a626150c2ad87a5005e00844f9834924de06a44c64021805e09fc4fc834924de06a40ea400980120084041869b00fa01743d2407d83da1edc4f9405d805e003412d84cb202601f41d98159010d0086041802f0012132c03d8391001a096c8178623243648d4248915903e619e2004c02f001214fc010828f0a82156c3d287a72026406c5d0800d00ba0e041d180a1040e0cdc313809f253a04aa04fc9a3018226a202ec0210a7e002414785410ab61e9c3d290131742406c04f805d0255027e004828f13e603044fc405da03600bc1a4926f0352089a010c0830d3614fc2a1855b0f4a404c0418ba1013e14fc2a1855b01061e94809800d005e0edc12d805d0386076402780210da9027e4f0802f001a096c29f85430ab61e941d9815920260024043c1a9033d01ee01785572181011e30c811104b64a7491a402f8106011c0d484cb00f600ba041c005010501ee054809f0166011c043810900f502ce15880b3001a011c25489f881670ac4084800d03260eb423489f0813f0eb4002809f001902a60d48047800a011a03dc00d026e064a023c047130200340c9804702060c1413e86f3124601ec4c1409f8166064a023c09f001a064c0238267139e14a41c440478152011a05bc61b0545011e0068193013e011c13381371299011e3358046813f027c05b808301d603b6379800c81d7132c01740b7801a064c0768193075602ce335810081530b6439287f3001a46cc0c9409f813e00341d780a90325027e04f9313008f00340238192813f155c04f80ab8f6e06ca054c44f0201027e29f846300190026004800c8113096c1c7904308a20682041c193001901ee34d8986805f04144e1401f8376005405f4005835a069c00680050a86261c1d7801f020227d411d80b31e05007e29380b708d900160068005013e007c017852300f603bc30d82ca80f70e842a2800d07020ce4364869b25961d7406c833f011100be00f83a1000a01ec0808083050600ba041c54513b60dfc11d819713b101ee00f83a10a8a0e0419c86c925961d7406c901306b6189c240401f800a069c00680a90a860e8c080801f131e0e0419c837f01d601ea002c1a7001a001404180ab01de03d630d907907b503be293931b028614fa055c3a10d921d74006869b0112186c83c8280811314fc1ea84b681070a0c00681a7000a020c13383a1020200bc0cc808881070e842a2838106721b24077807b01061d72002c98909f20e8c35089930de2045c4c58101243a12244c280f5000a00bc4c140a981f6045a00fc9830746040417585f7005e263c4c9801f03b202a4047900701560b9a07dc0fb09ad03be36487610eb60ce41c0869913fe01ea041c3d513f9007e30d801f010603243b440d180320f1205fc4a30b1102e632b86610da614e44f940b78de227c2059c1b906fe114a04bc3b72411020e0a08b5280c70e44512405d831e0c2a01dc26715ed00be169803a803b04cc1684019817e0972006c01d00ba00640b2802f12fe1514041800d137a000c4d688fb091a1d4c2ae402f80ba00740b2800d0032020c0018af315ae02dc518400d803a0034031801902ca025c36f802f04f224fc2478ae6812f0074031801900ba25fc2a280830aba1e941ea83571371020e29389b480330074031805d000625fc4d685450106088c4de8137240626e43f3875b0ab613e400c89b281071edc006401d803a018c00181650106025c29486bf0a8a02cc17189d7016f0e24077903e816714a435f88ff071202da04bc0630166020c1c5852906ce1f9c3ad81650d7e1a64105408382ca018c00e8083012e4c6c505890f091a) (ReplayFast.packedGroup 6 0x189c0fe83c70d0a0b348fc8562802f043400481ad022206a400b86df02c6040c65887212036027c05d81a4821b0d4c12d810d129613a40fa8139028d04360d680c8817712ec81f4017835a00e2004c00902120e3c2b480c8801306b40884003833202ec088800901920014001865f026e12642a381010279000e0648005000604ac24c84fd002d03260d480bb822200240b18199013e015c1d7834d05820cbc5d68aed02561fc406f874d02060c241d9825703d20e1c8cc807a81571b742b7403d8aee17ca002c1a50192001401d803d048a0414031c2af020500f6064800502560ae4082403b80f60ad40824005834a0324002803d0075015e3438198807b04242548555235a19f201dc0c9021206940558005821a0324084800506a606ca002c0c9034a04347838005007a0424069800900c61b7c6e7803b055604d41978140807b042405d4005819206940868f0700120e4436f83d106d6018c08482690de61bbc30c83790e1a0a24283850502e24a0419290eb16fe04c482e81f9200e00241df803d000a00ec0998e1d0526015c1818bc702b104ce08780df052235740ad819307c6059201dc19f065e00ea02bcd45023638fa002c17b048e1c1c002813300ae39143578e4680af015c83b41339d821abc763403d841a00f409982470e0e00147378f611e6a3e047c285c5053504ce0878d76807b38ac00287070079043606480f1821206a4080831b0012043434d809e81a30adc03d40c9834a055408840bb823e02ec09940c5818a034406480f11b0904be342850c824f15dc1ac40218a66112c01040bb822202ec08e4125a1064cf2091c5e90451047e05d807a80670e0c01983c2820306ac080410d835204aa080c1a90256069c5cb81110562040a07fc1a7022103e62ce80b481ef422c4f283fe81eb0d0c15f40f181a2106c6ca40d1818a032421884191b0d032621a843304c503161e78a59086e10847df40b99e763d242698e94816f07847b540b1899a133c76340a99e66085407640959eba3dc422d8dca811b0d14457400d8d0a0032040c051185d01ee03d897f035604ba03dc08111f604bc0d889b10a12152c09781b1136201ec36e89bd093226bc982808d13560ebc1a584a705be0ce44d6408d825e06c44d88081056223ea040c1af025d01ee04089b1011a26b403d869b137101ee03d812e811b04bc046807b87be04bc2a68b6f035e034c47d89b7012a01ec0518d3a812b26dc09781af11f615345b789b51366122c27b8fe4811b04bc4dc808d035e23ea046c08113621a148da8aed135e037c4d582b9092902060d8812e80f704bc03d81b1136101ee4ca833d025e06ac4bf83a1205a0d1c4de405f8a6614b45e8405d8a66431a02cc05f024e0ddc1b280070bfa3312023c5150a3606442bd84dc806f096c1db9176803f0e3c87d40038256000c0e28333001206e2001c12b007200dc00183290366007c02340398012044200fc3b703ea0584956927b037e0b3407c91ed042603ca00cc1ad025600640d38059074605540d28163070a152c24c8199003e040c10282de803f152c24c8199070a09441038fb9022d00660d6812b03c600640d680a10072132c0d38059003e055408484bb070a02340ea8677113e1fa437d809505fa1b8c03d8d9b00ba08bc11980a902d2020476540a981523a0c7dd80550809020604083eb248d02560e181c5078502360d680a1070a007c25d81a700320dcc0a681690af6070c0e280c5078604943ae875f01b2405c80d8195113e197c0a94059835a0a0c02c80b7068a0ca40d38351020a02341568102811b04040a1819702f2053c34481eb0e9e1c9462b405982fa01642a8860d09ba47c425184a101a207740b6405982fa060c0c381ad003e016403e8287023e183202cc44702aa02e402c8297046202ca02cc55100320d043d09201004a01648d88a508073043404a857b0946025404681810246480407f834106c20e94144401f81ea00e400c801f035a02da01cc1db003203240a280f5007206b407880f7027e0e4c22881a702aa0fcc1f8822d004a05240ef8935003203240a280f101ea0fcc0128155072604fc01c822d034e114407b81ad07e205240ef81ed02ba0bd400f812b016219240dd80050dc63e320f6d34525cd077e1a2817d25ce141c8c283bd04f5052617c82f102fa19cc25292e6828b04940bd810d221e4b9a09fc019028a04fc08680d1024902a60ef80a902aa06940f981ad097604740f6810304060aa409783a107c2052408b83e3205a02cc19e85f7020905260a4820703320ccc6378016840f05241c983451dc20734156810483db0e14101820503da4902102c333067a0664014810483db1d7c80d92b30bfa07b2101c31f013d07ce0d6812a83db055431a83b8815306b409583e103b604bc14180a883cf406c5e68477022d078e0aa81a483bf069c0b141db8192186c23841d9887a012c2014003800608920aac00302a907560018b2483a7000c13a41c580062c6a0e1c00319a906ee0018e4e8373000c4b241a58006285a0d0c00309f5067e0018b008333000c4f5419780062cca0c9c00314d9063e0018a1282f3000c5a14165800629920b1c0031321056e0018a6682b3000c52a4153800629320a1c00314bd05060018ad8827b000c593413780062c7a09ac00315bd04ce0018af0825f))) (q (q (ReplayFast.packedGroup 6 0x1cd47014027804e0424078800300b6010c02793150a9e1a540b58047028203ec23c85d90c5a04fc87287a2809f010c02d8003004e1a542a6805f009e03f4011859d088201dc77280b502fa057c2bd817500f20864059907307ea0bdc03f803307ba0b5c73c40238136008c04940778d2a15342ce8441016a01442bd405f8d2a01c403b80f8809f417c167404380b6013c0bd804280b702c406a805b01fa000c01380b1021205ec079831b0d0a041c02f80ce81e7153c2bd9103088245a423e84a107ee03ca02dc0b1000603c401381090216016c0a09103009a05ec686410b816203560bd804e819b38dc72284cf1c0d02c60018109004e0334058804f0136076a066c10909c20c6c34280cd01aa04646d884cf1bc5035606a8eb6820f25646c881151bd9033608484e10636033408986851fc5033608484e106361a147228fe3016204646fa40b18162017e056800301e2009c084805f019a2f5c30d810b02a2041c065c0710111017e0018bd70212032c0f2863d00bd02c6013810901d6033a03cc04f00f202c40138109021a11041fa90de821b0fbc22040798166046c08c804f004e01e46958217098102c605880028043051c010813303ad02c601380b117ae111c085c63b03ad02c608980b10216043c075810d0e4e068a087c0b1021603c408c81091b9205ec0c08dad1b4e043c0d181c7131a18d40a791f10635043e25584ad1b8a17fc6e6410d9c4606046ff84ab095a387c2ff8e288217009c084804f0166033e86f8051088102c626082b9066a2782027c1d90111010e3068694804f013c01d800301e202c408580cf0326009a01ec121007a0702013c043021207548e88635021e075c488810d004d033e058810b0086061c0278003007603c4084812f03ba15246f280cf23a2419c31a810f01810776078810903b2474431a817b23e2059418d41d98006075691f90b8825f04240258bc11ff61f6a085c0b1009e00ec001810902164ce40978d83028a35ec2d585f30ba617546c884cd063615342b6412f822a05846ed410b8236046469981531a5d02c60588088804f2a940138aac8163013c084810b03be3fec02580b08217044c0858de51bb605746f340b1830e02c4027803b01e204240bd80c903be474431a812e8193044c08580c8825f042431f812f23a21202097c109021e09dc10e8e0b23e2030434a812f03aa07746ef40b1809e00ec084808922fe01d42ee80a5009605ec167831b0162077408c868503b23f12087c25b05420a7c17284e2809f043c08480f103c6327406990df00a2013c0f080d124be0934001810901e2043c0f1854f03c2034c64e90df009e0144068925f03d6159c31b8a8083d7034431e824c83c7042408781e100062f5c0eb863b011107860228ffa821f000c084810f008a02943ed832483bf077c0f08e3d02a638d20f0c0bf02ba38c20efce3b1c660564721410f8006077c089810f021224ec0f08d7b028a360a0f0c05103b5077e0ef811b1c76058471841df9a8635040a98d3e83bb07746ea81491bb907760ae81951ba103266e98de7032a379201dc1b10007077c08480c903ba07840ef810324fe077c001803a83c303c40b141dd83be000c155807a806707740f081e30066198455741e3952e0adc8e08a7483c3077415c82b503c219848e08ad283c30ad415c91c115c5077e08480f10365077601782b90b95076e2a7867d167642fa0ecc1d902ba05147db41d99fea05247d741a38212068c15882b9151901a60348ae305562c1a078c1ab01e106166e68df30d5e37e2097c185056e04ba0eacdf5028a37620e3caa705722cba0e2c04d017902de0e380b71eca134c7c040b7899e02da0e1c13d1add06fe7e081451f4106f632b8801005d06ee0258008837306e40dd8fa3028a3f820ddc153026a3eb20dccfcf1f2e04f47e141a99f6a04f47f940bb80a6066c0a980ba834f0c847c841a3960e182c4b3400d8a8e00320d0c40f0bc9067e20781a0832f103c205401f885a007a0cac42b003d064e245801e830713dc00f41798852007a0bbc427003d05c61f2801e82db10cc00f416589e2007a0b0c421003d057620f801e82b7107400f41598836007a0a9c419003d053620b801e8293105400f41458826007a09ac411003d02fe218801e816302c409a4023804602fa0a1c5ab03b105060808252827f031c0de413d884a007a09cc563063647fc14740b181623aec2698ff4826f09c42cf8291057a1d143a184850ec6068a09aceb31f9213447eb4133894a03ca098c1cf213611cc26f844d03f502ce0598ca8821b0ad415c8ae081a308c4224801e818b117485840858c26021406392b0817702ec6db82711bc102ee13782731dfd02ce08d81151b8d022622380c5003d018e04a8dc508b2371a030c3e3003d015e2a686dd16dd0136283850e803b00741be401f816606c44f781af120a007c5018033a382034200fc01f13de06c4059401f8166007c01989050562271415c899f0ac20adc4f1929f136500ce0d780b2803f06ac4c44017874600ca004c40114fa0ffa001c1ad0006002412d81a9035a0ec4088838f02c64664100801702ee088402640178402096c1d8838f003e02240618060801300240d68063022100260828009021a040a004c017001206b408883c906a606a40b180df15da2f1c30d867f00ae) (ReplayFast.packedGroup 6 0x14a01dc18101aa028c00b8187015a02cc01d8f591f3a016e0c189610666259a029c13d017e3ecc22e8dd68077027401480a300c22422014c0a308ae00d404e8099041a001c0c9805b048e0924120807f036a02140b88061005209a45b582870e062dfc94880eb015e043439480a7050a0a740a5839700763884733817b00ca3a7201dc03b1c763d0473b82d705222bd201dc6ad0cee06e2014c0a3000e083404c809d08ae00d40c9805b048e09240428061002e034c029802915b600ec1998ae2810b115c7ac80851ba60a1c08f40859f4201fc13881b516fe4a44075810d014e38bc0a58e71007e2f8c0bd872900ca3aa202dc0a30326115c01a8007010e023c042802b032a016a042c0a3010a115c01a8193011e04040038087002e02d404f80a303263e7438882430d5e3d6205ac09d08ae034c1349291014e2dfc0518193013208340b88061032a263471d80dd01be027c7a081b70b8a07bc39b9069098e1c0c03f81cd029639dc0948570813f18d46fe408f8146115c01a81931fb6028c03ec07d1f3d021e22b80eb005a062a042c0070c7d01f60a28fbe80b70324717402d806205740ca8f8e803f033c0438085003e15d4368817d0169007e05580b3010a021c0478019000e033c016805b0baa2d1c1778693016a17cc250817d02f6059c25e8c5301da009400f805f037200e403e80d3013e046408d86ad1a65016e06784db22d2013431d9226805b02ac0478007019e179c05a80c702fa05ec0b3844101da136c8b4851b009a128402d863b005a0cb42fd40ed819e136417782f7200e01f48394085810e033c0ba84e10baa02d200cc019010a03b40b783730baa05a4772401989360062042c17506e501f6034819120610066096817b0111001e00c817b00fa001c21f808481ab126c08240d1802e02d2062c0c5035202fc0bb8fac810b005c00c817b019e03ea003c01902f6044405680b30bfa033c02585b101aa023431e800706e6328420291d30c36119405184e1049e02142ee868f043a009c47c40198032034404480cf0c7a03bc073836281a3033c223863d0c6e2a04046401f803e03440bc81c281a335ac0b68f5a8033034431e8441003104460be807d030e111c0c38089030e033c31e863701de039c0928018821f043c6f581151b1d043e08d81191a6d043606980af20210126086810f02a60122087cf59028a3d8a086cf651eda04d47ad403180623e747c881591f4d00c60188fbd02923f6a018c13502ee3f22002c031000901e603c800480bb0174002410b83760012083c1c50009041685b80048207076c00240218042001207fc1d5000903f61a3800481f306f4002405780ae001207bc36d0009013602680048013002400240ab8156001207ace11000903ce0eb800481e31f6c00240ef87ce0012076c8010009039e5b7800481cb2f5c00240d797a2001206ad0e50009033e2a68004819b153c00240cb8a62001205ec6dd000902b60d88004813706ac002408d8ace001203bc535000901a62998004809304f47ab403384d608bc25c4031894602f200bc069002205a400281d100ee061c04c8181009601240229067002e021c36e8033058a0bdc046835f072600c489b8150806701dc0c380690132021c00b80450092074400281b1016605a401982870c7247c2019c6770066033403d826f0309021e00b8169019d005e0028551002d018e03180ef01d901de002855100ee005e00b856680ef05a4067808880d300140b480e5009a01a48f8860d0c76032a034c087068a0b140b480ad174a00141fd80e50946009402684a103a206c40598077016202240c0809b011a03d43d9867305da16bc02e805f01a6028404f818300d102b60028087068a03942518025009a0744059855102d202940c480ad01a2033e31d91f0815b0d1407387411a2203dc056820f17b634243f64087800a039402686dd03a203942518025000a021c1dd80ad0fb5033678e807f017e3c5a043c1d107fe074433b810102d247c430681b90c4e03645e38086818b3fa47d181951fc102ce0d780048143066c03d402f82da054c09e8d78800700bc36e8003014102c631d863d0082048a054cf6702863d5a050c6e302aa06ca019c03312a9027e483807b005618140c1897a80ef0e5403b409b868a06bc0c0831505ee0d7c5608298811b0d14162809b02d2023477081af15820c8c0558e54813715340b491b080ef1b7403b4095850e01ea03cc1cf017901de29a835c8007000c07f406381523bb202fc05f037e04f40a98f9480bf3f747d481351f95007e7ac8f6d003e35b201cc0391f3a35ec0b08f8e807300e400f814d1f7900e66c181451b1500a604a80c500c5006600c8fb11fca05e46cb401980323e940b68d80803304f400f8d92802f05a4282850709b9001602f8005003201ea002c079000a066400b809f007201dc081812b00520acc082407780f20aa4095401780f204ac19c807902560b4c03b80a102aa06941d183830786005c3af81e7023901de04d8110800b0bf4002807902560ccc0588163073a0e0c1348a63205a1d743af8117202e406c62b91e9031e01dc08e40b181fe026e03c82b7025501de1bd8077058501e60d6805e80ef4d2c5ee405f8006044202dc4b525e5013e0218113008f035c0e584d1099a3aba021c0cd008613442698e328087)) (q (ReplayFast.packedGroup 6 0x5c22b804512e6061c191800b016d005e038801e80170c6c021804f0d0a00cc00588f9048e036c09b80170171007e02c80cd07f1006601f81c8800f001c04480190c7603ca00cc0e5000f002404080888007007c02980030032001c02890090111001e01a800701ad00d6029801f0032420c01a808880a7007c0018008803f007c001817d025a47c4223863b0099007e0678053003e039c31d81f6803f000c00f844080670cf419a895a803f014c2f580190be2000c05980ab080a401c00f801100a20154529867702d213cc01980f9021e23e2029c003088d010606088f8807f127432480f6801b0cf4006403b80ee02f42334039807200ec6c481531b2500ee0b681611f8d00e67f28d9702b63f4a018c63d1fc900be6f28dd5026a3772015cddb028a374a014c1a7005213342678eac80530674753402582320074483845d00be008631e8637150203d200ec01d0061000600080090136011403480f1218e01c487585a700b2008200dc06908e211bc31e85110119002601c802f007200246be81351b09005e74c84cf1e7d003e2e980f2801300e40ad81791f2100161938eb0800705ec004801b06e6138409680050a32146c250803b0052000c0338093001e3cec11e8483231e0c6413086ab1d0a3f3a007c009003605ec1b98067000a024c0018029007604b4250851b0a32050c270800f0906463c18c82611d0a1abc3568fd4801f1abc79e4003803602cc004804b03020194265818102f6006c0048373028600ec0148025001e000c09684a109c202b400380171e8a3a547a1859300da170c01581970ef21efc19a81a0802f1abc74b80170b9240e47a5401780560cd4260400f9cc21abc7314003804a00a401d817b0012006c09684a10a0e0dcc0a1800509c2061c0c080ad09960bf400b817f0d1e024c0038107014e010477092ab007e003c7318e531cca08ac00140418b722f1480380c30261003e0bf82fd1dc24aac357800e804b00a40bd80b30012006c09684a10a36146427083730286001402581810996038c03a8483231e0c64052802505fa09840538e85007e1abc265800f0d5a39fa007c00f0d5a3c72007c00f0d5a3b1201fc03f1d7639ec789800f80da04a4007403f807e1aac73e403f8b8600ac3558ebe805701b401540298076006c0bd800906e6050c0c381810996014c01f8f2d1cd23a7c7b28f79090604a403685c305fa00a201fc17b0012006c00280530126029c01d812d0a360dcc0a184e107c2061c0c084cb008202a47978e6b1d42038c241812900da3ba417e800f9e1606d401f800e808305ec004801b000a014c049803b025a128428d851909c20dcc0c380411e52120c8c7831904c23a143548f68808305ec004801b00a6001c0028093007604b428d85170a0e13841b981870302132c2e1805709060bf402085ff0d523dd47518e6d027601b46da4041a31e177406783f1027e18bc02040579d263cac03686a91e6617fc22b81d280a700ec00d817b00120dcc0a18187002e120c7968f2902ba3cba01dc17b00360dcc0a181870076016c02b805302a605747b7405380ae016c2e8806f007606dc0bd800900360dcc0a1800509c2061c0c084cb0126065c00387730eee1e5c0cf805300ba3a82029c4cb0ba201bc0cb87790f7e07a40a186a900a617fc074900700c616440d0405380de115c1f8805303a643ba02ec0a7028639ac09484ad098e3e0c01f85ff00f20174774405780b61744037803b02f6006c2658067032e1dec39f86ad0d5e204c1b9814309c2015c7624067803602cc004804b0302019202dc01b01660024025818100b6019608580619ff603c202dc05b0076006c0bd800906e6050c00281810126001c03086af1d65018605381b706e6050c265806b06021abc73a81291e161c6c35684c71faa00fc2ff80791dfa01760618bc480b700ec0bd801b09c20dcc1f0818701521aa47b480578b6a014e055904e807702cc004801b02f6061c0c0803b1eca012c06784cb00a6029403981430f663f243558fce80a708f4758808b1ce500ee00d804b001205ec0c38181099601bc2e88373028600ec74f8ebb043e014c0cb80070ef23af43df85930341014e74f8373015a005c68887b305b60bdc1ee403b803605ec1b981430ba201bc0c084cb0076103418081e90eee1dec17d873f02ae07c409480668077006c0bd837302861744037818709963de401d8197000e1de47bd87bf0b26086c0d0403b82863de40ac8f6c804730dc18083031d81006e0bd91f102f6033c00d80230c62034200dc17b0166002400d81070c7610fa016c287014100ae0948029a24a065a00ec01d017e00b200ec07d02a604f47c9401b8026006c05240098012028c00b80910132061c0c0809b015a033c02b8019000e000401484031a2203843d9816b05ee1c1c25181cf004a02bc061801d028605441de4029800e0174004c1810146026400480d5005600a401d8183140900ee051802b0156060404c800901aa00a400b817b030e02b401d801f006100ee33b803b0b96014c0c68a0480a70ce41f4403b818a3dfc73e8ebf048e090478b8f4705ae0c0458c402b800e06040518099001203540c380ad0166241c01d80ab00a600ac06983fd0cee25547d684591fed014e055890701aa005c09e80530cee255402d8f5e80a7001c00f83fd01a6) (q (ReplayFast.packedGroup 4 0x1e05d8094800b0014000801d0012091c003802f0056054c09e8dd0800f000400e800301660c6c0038165006200b2003c01d003602cc0124005801e004c00180b30636000400e8009003605ec0028165005e0104003800b064600a405c845b00462a92003c5d70079001600780090302012400e80050bae17cc2d4803b0da2131400381b8800b003c004817b0002007400d80490026000c059831b00160c8c0148033027a04d40c98005067a2cb2005c00f003a000c005400f801e02cc0018019185e45bc00a801114a617542eb85d3013605cc04b931501fd0066044804b002f10042da81270105003e0598019001e0222009c017000602cc18d8013003e003e007916e803f000c059831b002e004c044801980960182009c09b0006004c044804b02f610040938046802702cc0018c2f22de004c0088a530baa175c2e98399012e0b1a00bc00301660c6c00e800902f6011c005c5d5024e17ca003c33d0b9500060038045016600040818071003e03aa000c0030002007400380450f66100c2bb85750d22061c0414001800e0114059800b201200040038045016603ac081400b800e0114059800b064a4a445e080a503020414026849d0161002e0038003002e002c0c08018802f02cc23580008017001c0bd80ad0166000c0658139000e) (ReplayFast.packedGroup 3 0x26c0568001130e02b4000800713e2000c07e89f880070ebc0018685015a00141b78aed236a01ec06c80df13c200dc4e140078002026c0568003000a03344c3868515da036406f8d09138500060008003000a0ae404d897d015a000c00281090572009c28482b1132e1a6c1db9199133207fc02c83688007000c05680b3063500160598001015a240c00288f9070a0032002c0fd121d000600080a314f100060008005030e00e2000c005030e0224000863d0016061c004906b000d00160568001000a002e034918501e618e40724005800a002c044804b0006005a005c001000a002c83580d70c7a0392005c0010042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31683 : (runProg 6 (evenMask 217) (s31683,get4 s31683 0) p31683).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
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
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h60 h63 h64 h76 h78 h80 h99 h103 h104 h108 h120 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s31683 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3988,Z7840,(R u1 Z3 1)⟩,⟨Z980,(R (R Z5152 u14 14) u78 78),Z980,Z980⟩,⟨Z1761,(R Z6232 u64 64),Z1761,Z1761⟩,⟨Z2743,Z7054,Z2743,Z2743⟩⟩,⟨⟨(R Z162 u12 12),Z4254,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1140,Z5321,Z1140,Z1140⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),Z6512,(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7285,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4756 u14 14) u78 78),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1368,Z5527,Z1368,Z1368⟩,⟨(R u45 Z2303 45),Z6660,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3352,(R Z7536 u99 99),Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5059 u14 14) u78 78),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1501 29),Z6012,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2513 113),(R Z6847 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3675,(R Z7716 u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4124 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z999,Z5197,Z999,Z999⟩,⟨Z1827,Z6358,Z1827,Z1827⟩,⟨Z2779,(R Z7120 u104 104),Z2779,Z2779⟩⟩,⟨⟨Z186,Z4308,Z186,Z186⟩,⟨(R Z1197 u88 88),Z5350,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2121 109),Z6546,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3056 60),Z7347,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u80 Z384 80),Z4782,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1409,Z5606,Z1409,Z1409⟩,⟨(R u109 Z2328 109),(R Z6698 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3462,(R Z7556 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z5079 u14 14) u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1556 29),Z6050,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2530 49),(R Z6894 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3741,(R Z7743 u104 104),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4147 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1025,Z5228,Z1025,Z1025⟩,⟨(R (R (R Z1866 u99 99) u104 104) u108 108),Z6396,(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R (R Z1866 u99 99) u104 104) u108 108)⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),(R (R Z7151 u64 64) u104 104),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨Z277,Z4422,Z277,Z277⟩,⟨(R u29 Z1255 29),Z5397,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2184 u108 108),(R Z6582 u99 99),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7381 u108 108),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z489 76),Z4813,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1440,Z5736,Z1440,Z1440⟩,⟨(R u45 Z2383 45),(R Z6740 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3528,(R (R Z7605 u104 104) u108 108),Z3528,Z3528⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5103 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u24 Z1611 24),Z6090,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u49 Z2577 49),(R Z6958 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3800,(R (R Z7771 u99 99) u104 104),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4172 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1082 93),Z5268,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1946,Z6432,Z1946,Z1946⟩,⟨(R u60 Z2962 60),(R Z7220 u108 108),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z314,Z4562,Z314,Z314⟩,⟨Z1342,Z5455,Z1342,Z1342⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z6616 u104 104),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨(R u120 Z3310 120),Z7512,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u76 Z544 76),Z4842,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1485 93),Z5976,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6811 u108 108),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3618,Z7695,Z3618,Z3618⟩⟩,⟨⟨Z931,(R (R Z5127 u14 14) u78 78),Z931,Z931⟩,⟨Z1712,Z6148,Z1712,Z1712⟩,⟨Z2628,(R Z7004 u99 99),Z2628,Z2628⟩,⟨Z3875,(R (R Z7800 u104 104) u108 108),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3996,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z986,(R (R Z5160 u14 14) u78 78),Z986,Z986⟩,⟨(R Z1788 u39 39),Z6252,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u120 Z2762 120),Z7082,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z166 u12 12),Z4260,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1145 u88 88),Z5330,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2041,Z6520,Z2041,Z2041⟩,⟨(R u60 Z3009 60),Z7310,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z353,(R (R Z4761 u14 14) u78 78),Z353,Z353⟩,⟨Z1382,Z5536,Z1382,Z1382⟩,⟨(R u109 Z2315 109),Z6674,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3359,(R Z7541 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z5063 u14 14) u78 78),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1507 29),Z6020,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2517 113),(R (R Z6855 u64 64) u99 99),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3707,Z7730,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4132 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1003,Z5208,Z1003,Z1003⟩,⟨Z1831,(R Z6366 u99 99),Z1831,Z1831⟩,⟨(R u63 Z2802 63),Z7125,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u1 Z195 1),Z4326,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1203 24),Z5357,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2150,Z6558,Z2150,Z2150⟩,⟨(R u60 Z3066 60),(R Z7354 u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u1 Z408 1),Z4788,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1413,Z5645,Z1413,Z1413⟩,⟨(R u45 Z2332 45),Z6713,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3488,(R Z7579 u99 99),Z3488,Z3488⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z5086 u14 14) u78 78),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6062,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2550 113),(R Z6909 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3760,(R Z7749 u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4152 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1035,Z5238,Z1035,Z1035⟩,⟨(R (R Z1870 u104 104) u108 108),Z6408,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u113 Z2921 113),(R Z7162 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z289,Z4470,Z289,Z289⟩,⟨(R u93 Z1287 93),Z5420,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2188 u108 108),(R Z6590 u99 99),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3196,Z7390,Z3196,Z3196⟩⟩,⟨⟨(R u76 Z501 76),Z4819,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u76 Z1445 76),Z5759,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2395 45),(R Z6772 u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3555,(R Z7616 u108 108),Z3555,Z3555⟩⟩,⟨⟨Z906,(R (R Z5108 u14 14) u78 78),Z906,Z906⟩,⟨(R u80 Z1642 80),(R Z6098 u64 64),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2587 49),(R Z6985 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3820,(R (R Z7776 u99 99) u108 108),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4190,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1095,Z5283,Z1095,Z1095⟩,⟨Z1968,Z6444,Z1968,Z1968⟩,⟨Z2982,(R Z7241 u108 108),Z2982,Z2982⟩⟩,⟨⟨(R Z324 u39 39),Z4600,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1348,Z5466,Z1348,Z1348⟩,⟨Z2244,(R Z6630 u108 108),Z2244,Z2244⟩,⟨Z3319,Z7516,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z548 76),Z4854,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1489 93),Z5988,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2490 49),(R Z6817 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3633,(R Z7702 u99 99),Z3633,Z3633⟩⟩,⟨⟨Z936,(R (R Z5132 u14 14) u78 78),Z936,Z936⟩,⟨Z1734,Z6182,Z1734,Z1734⟩,⟨(R u120 Z2661 120),(R Z7011 u104 104),(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3879,(R Z7805 u104 104),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4006,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z991,(R (R Z5176 u14 14) u78 78),Z991,Z991⟩,⟨Z1819,Z6270,Z1819,Z1819⟩,⟨(R u120 Z2771 120),(R Z7087 u104 104),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u76 Z175 76),Z4273,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u24 Z1154 24),Z5335,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R Z2051 u39 39) u56 56),(R Z6530 u64 64),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7314,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z360,Z4768,Z360,Z360⟩,⟨Z1394,Z5545,Z1394,Z1394⟩,⟨(R u109 Z2319 109),Z6681,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3384,(R (R Z7545 u64 64) u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5068 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1530 93),(R Z6028 u64 64),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2522,(R Z6861 u104 104),Z2522,Z2522⟩,⟨Z3719,(R (R Z7734 u99 99) u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4137 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1007 24),Z5213,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1835,(R Z6376 u108 108),Z1835,Z1835⟩,⟨(R u120 (R u103 Z2819 103) 120),(R (R Z7137 u99 99) u104 104),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4350,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1209 24),Z5368,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2157,(R Z6566 u64 64),Z2157,Z2157⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7363 u99 99) u108 108),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4793,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1418,Z5657,Z1418,Z1418⟩,⟨(R u109 Z2356 109),(R Z6723 u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3495,Z7583,Z3495,Z3495⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z5091 u14 14) u78 78),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1580 93),(R Z6070 u104 104),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2554 113),Z6930,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3764,(R (R Z7753 u64 64) u108 108),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4163 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1039,Z5247,Z1039,Z1039⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6416 u99 99),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2934 113),(R Z7181 u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z296,Z4526,Z296,Z296⟩,⟨Z1304,Z5426,Z1304,Z1304⟩,⟨Z2199,(R (R Z6598 u64 64) u99 99),Z2199,Z2199⟩,⟨Z3208,(R Z7492 u99 99),Z3208,Z3208⟩⟩,⟨⟨(R Z533 u12 12),Z4828,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u76 Z1453 76),Z5805,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6799 u108 108),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3582,(R Z7622 u64 64),Z3582,Z3582⟩⟩,⟨⟨Z922,(R (R Z5115 u14 14) u78 78),Z922,Z922⟩,⟨(R Z1654 u88 88),Z6126,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2591 49),(R Z6992 u99 99),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3830,(R (R Z7780 u99 99) u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4210,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1108 24),Z5301,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1973 u104 104),Z6496,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2992,(R Z7249 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u103 Z333 103),Z4668,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1354,Z5476,Z1354,Z1354⟩,⟨(R u60 Z2250 60),(R Z6638 u108 108),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3325,(R Z7521 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z558,Z4862,Z558,Z558⟩,⟨(R u93 Z1493 93),(R Z5996 u99 99),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2498 49),Z6833,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3642,(R Z7707 u104 104),Z3642,Z3642⟩⟩,⟨⟨Z960,(R (R Z5139 u14 14) u78 78),Z960,Z960⟩,⟨Z1750,(R Z6198 u99 99),Z1750,Z1750⟩,⟨(R u120 Z2673 120),(R Z7017 u108 108),(R u120 Z2673 120),(R u120 Z2673 120)⟩,⟨Z3883,(R (R Z7816 u64 64) u104 104),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4028,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z995 24),Z5193,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1823,Z6288,Z1823,Z1823⟩,⟨(R u120 Z2775 120),Z7093,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u76 Z181 76),Z4288,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1190,Z5342,Z1190,Z1190⟩,⟨(R u45 Z2084 45),(R Z6538 u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7330,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u24 Z369 24),Z4772,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1404,Z5589,Z1404,Z1404⟩,⟨(R u109 Z2323 109),Z6690,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3422,(R Z7550 u108 108),Z3422,Z3422⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5075 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1552 u78 78),Z6036,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2526 49),Z6876,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3733,(R Z7739 u99 99),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4142 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1018,Z5223,Z1018,Z1018⟩,⟨Z1839,Z6384,Z1839,Z1839⟩,⟨(R u120 Z2868 120),(R (R Z7144 u64 64) u99 99),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z247,Z4376,Z247,Z247⟩,⟨(R u24 Z1218 24),Z5380,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2179,(R (R Z6574 u99 99) u108 108),Z2179,Z2179⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7376 u64 64) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),Z4801,(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨(R u60 Z1426 60),Z5710,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2361 109),Z6729,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3501,(R Z7590 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5096 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1591 93),Z6080,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2558 113),(R Z6951 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3774,Z7761,Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4167 u14 14) u78 78),Z87,Z87⟩,⟨(R u29 Z1044 29),Z5259,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1936,(R Z6424 u108 108),Z1936,Z1936⟩,⟨(R u60 Z2947 60),(R Z7207 u104 104),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z300,Z4546,Z300,Z300⟩,⟨Z1322,Z5438,Z1322,Z1322⟩,⟨Z2231,(R Z6606 u104 104),Z2231,Z2231⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7496,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z537 u12 12),Z4836,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1469 29),Z5958,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2456 u64 64),(R Z6805 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3596,(R Z7689 u104 104),Z3596,Z3596⟩⟩,⟨⟨Z926,(R (R Z5120 u14 14) u78 78),Z926,Z926⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6136 u99 99),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2612 113),Z6999,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3866,(R Z7789 u99 99),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4227,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1127,Z5316,Z1127,Z1127⟩,⟨(R u103 Z2019 103),(R Z6504 u104 104),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2996 u124 124),(R Z7269 u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z340,(R (R Z4752 u14 14) u78 78),Z340,Z340⟩,⟨Z1358,Z5519,Z1358,Z1358⟩,⟨(R u60 Z2259 60),(R (R Z6652 u64 64) u108 108),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3333,(R (R Z7531 u99 99) u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z594 76),Z4883,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1497 93),(R Z6004 u108 108),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2509 113),(R Z6839 u99 99),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3649,(R Z7712 u108 108),Z3649,Z3649⟩⟩,⟨⟨Z969,(R (R Z5146 u14 14) u78 78),Z969,Z969⟩,⟨Z1755,Z6214,Z1755,Z1755⟩,⟨(R u113 Z2720 113),Z7024,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨(R (R Z3979 u14 14) u78 78),(R Z7825 u108 108),(R (R Z3979 u14 14) u78 78),(R (R Z3979 u14 14) u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3990,Z7844,(R u1 Z4 1)⟩,⟨Z983,(R (R Z5155 u14 14) u78 78),Z983,Z983⟩,⟨Z1762,Z6242,Z1762,Z1762⟩,⟨Z2752,(R Z7059 u99 99),Z2752,Z2752⟩⟩,⟨⟨(R Z163 u12 12),Z4255,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1142 u88 88),Z5327,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6514,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z7291 u64 64),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4757 u14 14) u78 78),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1369,Z5532,Z1369,Z1369⟩,⟨(R (R u45 Z2312 45) u61 61),Z6664,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3353,(R Z7537 u99 99),Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z5060 u14 14) u78 78),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1502 29),Z6014,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2514 113),(R (R Z6848 u99 99) u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3689,Z7720,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4126 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1000 24),Z5202,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1828,Z6360,Z1828,Z1828⟩,⟨Z2780,(R Z7121 u108 108),Z2780,Z2780⟩⟩,⟨⟨(R u76 Z187 76),Z4314,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z1198 u88 88),Z5353,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2122 109),Z6548,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3060 60),Z7350,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u80 Z390 80),Z4784,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1410,Z5611,Z1410,Z1410⟩,⟨Z2329,(R Z6700 u64 64),Z2329,Z2329⟩,⟨Z3463,Z7559,Z3463,Z3463⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z5081 u14 14) u78 78),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6052,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2531 49),Z6899,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3756,(R Z7745 u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4148 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1029,Z5229,Z1029,Z1029⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z6398 u64 64),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),(R Z7152 u108 108),(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨Z283,Z4426,Z283,Z283⟩,⟨Z1278,Z5398,Z1278,Z1278⟩,⟨(R Z2185 u108 108),(R Z6584 u99 99),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7382 u64 64) u108 108),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z495,Z4814,Z495,Z495⟩,⟨Z1441,Z5738,Z1441,Z1441⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6741 u108 108),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3545,(R Z7612 u108 108),Z3545,Z3545⟩⟩,⟨⟨Z883,(R (R Z5104 u14 14) u78 78),Z883,Z883⟩,⟨(R (R Z1629 u16 16) u64 64),Z6092,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2578 49),(R Z6963 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3811,(R (R Z7773 u99 99) u104 104),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4182 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1083 93),Z5271,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1948,Z6434,Z1948,Z1948⟩,⟨Z2965,Z7221,Z2965,Z2965⟩⟩,⟨⟨Z321,Z4564,Z321,Z321⟩,⟨Z1343,Z5457,Z1343,Z1343⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z6620 u104 104),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7513 u99 99),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z545 76),Z4843,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1486 93),Z5978,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u80 Z2471 80),Z6812,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3619,(R (R Z7697 u99 99) u104 104),Z3619,Z3619⟩⟩,⟨⟨Z932,(R (R Z5128 u14 14) u78 78),Z932,Z932⟩,⟨Z1723,Z6150,Z1723,Z1723⟩,⟨(R u60 Z2648 60),(R Z7007 u99 99),(R u60 Z2648 60),(R u60 Z2648 60)⟩,⟨Z3876,(R (R Z7801 u104 104) u108 108),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3998,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z988,(R (R Z5163 u14 14) u78 78),Z988,Z988⟩,⟨Z1789,(R Z6258 u99 99),Z1789,Z1789⟩,⟨(R u120 Z2763 120),Z7084,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z167 u12 12),Z4266,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1146,Z5331,Z1146,Z1146⟩,⟨Z2043,Z6524,Z2043,Z2043⟩,⟨(R u63 Z3018 63),(R Z7311 u99 99),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4762 u14 14) u78 78),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1383,Z5537,Z1383,Z1383⟩,⟨(R u109 Z2316 109),Z6676,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3373,(R Z7542 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5064 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1509 29),Z6022,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2518 113),(R (R Z6856 u104 104) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3708,(R Z7731 u64 64),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4134 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1004,Z5210,Z1004,Z1004⟩,⟨Z1832,(R Z6368 u99 99),Z1832,Z1832⟩,⟨(R (R Z2810 u39 39) u56 56),Z7126,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u1 Z206 1),Z4331,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 Z1204 24),Z5358,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2151,Z6560,Z2151,Z2151⟩,⟨(R u60 Z3067 60),(R Z7355 u108 108),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u1 Z420 1),Z4789,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1414,Z5653,Z1414,Z1414⟩,⟨(R u45 Z2334 45),Z6718,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3489,(R Z7580 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z5088 u14 14) u78 78),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1567 29),Z6064,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2551 113),Z6918,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3761,(R Z7750 u108 108),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4155 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1036 u88 88),Z5240,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6410,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2927 113),Z7165,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z292,Z4476,Z292,Z292⟩,⟨(R u93 Z1292 93),Z5421,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2189,(R Z6592 u99 99),Z2189,Z2189⟩,⟨Z3205,(R Z7396 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R Z510 u78 78),Z4820,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u76 Z1447 76),Z5768,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6793,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3559,Z7619,Z3559,Z3559⟩⟩,⟨⟨Z907,(R (R Z5109 u14 14) u78 78),Z907,Z907⟩,⟨(R u80 Z1644 80),Z6102,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2588 49),Z6987,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3823,(R (R Z7777 u99 99) u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4192,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1096 24),Z5292,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1969,(R Z6446 u64 64),Z1969,Z1969⟩,⟨Z2989,Z7242,Z2989,Z2989⟩⟩,⟨⟨(R Z325 u39 39),Z4616,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1349,Z5471,Z1349,Z1349⟩,⟨(R u60 Z2245 60),(R Z6632 u108 108),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3320,Z7517,Z3320,Z3320⟩⟩,⟨⟨Z554,Z4857,Z554,Z554⟩,⟨(R u93 Z1490 93),Z5990,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2492 49),Z6829,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3635,(R Z7703 u99 99),Z3635,Z3635⟩⟩,⟨⟨Z941,(R (R Z5133 u14 14) u78 78),Z941,Z941⟩,⟨Z1735,Z6190,Z1735,Z1735⟩,⟨(R u120 Z2666 120),(R Z7013 u104 104),(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3880,(R Z7806 u104 104),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4009,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z992,(R (R Z5178 u14 14) u78 78),Z992,Z992⟩,⟨Z1820,Z6272,Z1820,Z1820⟩,⟨(R u120 Z2772 120),(R Z7088 u108 108),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u76 Z176 76),Z4274,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u24 Z1155 24),Z5338,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z6532 u64 64),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7321,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u24 Z363 24),Z4769,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1395,Z5570,Z1395,Z1395⟩,⟨(R u109 Z2320 109),Z6682,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3385,(R Z7546 u108 108),Z3385,Z3385⟩⟩,⟨⟨Z724,(R (R Z5071 u14 14) u78 78),Z724,Z724⟩,⟨(R u93 Z1531 93),Z6030,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2523 49),(R (R Z6862 u64 64) u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3722,(R Z7735 u99 99),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4138 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1008 24),Z5215,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1836,Z6378,Z1836,Z1836⟩,⟨(R u120 Z2820 120),(R (R Z7138 u99 99) u108 108),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4362,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1212 24),Z5373,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2159,(R Z6568 u64 64),Z2159,Z2159⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7364 u99 99),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u65 Z452 65),Z4797,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u60 Z1420 60),Z5658,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2357 109),(R Z6724 u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3496,Z7585,Z3496,Z3496⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R Z5092 u14 14) u78 78),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u93 Z1581 93),(R Z6072 u104 104),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2555 113),Z6946,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3765,Z7754,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4164 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1040 u88 88),Z5248,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6418 u104 104),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2939 113),Z7202,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z297 u78 78),Z4530,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1307,Z5432,Z1307,Z1307⟩,⟨Z2209,(R (R Z6600 u64 64) u99 99),Z2209,Z2209⟩,⟨Z3209,(R Z7493 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R Z534 u12 12),Z4829,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u76 Z1456 76),Z5845,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u109 Z2421 109),Z6800,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3585,Z7625,Z3585,Z3585⟩⟩,⟨⟨Z923,(R (R Z5116 u14 14) u78 78),Z923,Z923⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6128,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2602 113),(R Z6993 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3854,(R (R (R Z7781 u64 64) u99 99) u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4216,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1111 24),Z5313,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1974 u104 104),(R Z6498 u99 99),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2993 u124 124),(R (R Z7258 u99 99) u108 108),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z334,Z4676,Z334,Z334⟩,⟨Z1355,Z5479,Z1355,Z1355⟩,⟨Z2253,(R Z6640 u108 108),Z2253,Z2253⟩,⟨Z3327,(R Z7522 u99 99),Z3327,Z3327⟩⟩,⟨⟨Z564,Z4863,Z564,Z564⟩,⟨(R u93 Z1494 93),(R Z5998 u104 104),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2505 49),Z6834,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3644,(R Z7708 u104 104),Z3644,Z3644⟩⟩,⟨⟨Z962,(R (R Z5141 u14 14) u78 78),Z962,Z962⟩,⟨Z1751,(R Z6204 u104 104),Z1751,Z1751⟩,⟨(R Z2678 u124 124),(R Z7019 u108 108),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3885,(R Z7820 u108 108),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4042,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z996 24),Z5194,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1824,(R Z6292 u64 64),Z1824,Z1824⟩,⟨(R u120 Z2776 120),Z7096,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u76 Z182 76),Z4292,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1193,Z5343,Z1193,Z1193⟩,⟨(R u109 Z2110 109),(R Z6540 u104 104),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z3051 u127 127),(R Z7344 u99 99),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u24 Z372 24),Z4773,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1406,Z5593,Z1406,Z1406⟩,⟨(R u109 Z2324 109),Z6692,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3424,(R (R Z7551 u64 64) u108 108),Z3424,Z3424⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z5076 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1553,Z6038,Z1553,Z1553⟩,⟨(R u49 Z2527 49),(R Z6882 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3735,(R (R Z7740 u64 64) u99 99),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4143 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1019,Z5224,Z1019,Z1019⟩,⟨Z1844,Z6386,Z1844,Z1844⟩,⟨(R u120 Z2871 120),(R (R Z7145 u104 104) u108 108),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z263,Z4378,Z263,Z263⟩,⟨(R (R u24 Z1223 24) u56 56),Z5383,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨Z2180,(R (R Z6576 u99 99) u108 108),Z2180,Z2180⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7377 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z483 u12 12),Z4802,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u60 Z1428 60),Z5711,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2363 109),(R Z6730 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3503,(R (R Z7598 u99 99) u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5097 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1593 93),Z6082,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2574,(R Z6952 u108 108),Z2574,Z2574⟩,⟨Z3793,(R Z7767 u64 64),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4168 u14 14) u78 78),Z88,Z88⟩,⟨(R u93 Z1070 93),Z5261,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1937,Z6426,Z1937,Z1937⟩,⟨Z2952,(R Z7208 u108 108),Z2952,Z2952⟩⟩,⟨⟨Z302,Z4553,Z302,Z302⟩,⟨Z1327,Z5447,Z1327,Z1327⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z6608 u104 104),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7498,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u76 Z539 76),Z4838,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1473 29),Z5964,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6807,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3613,(R Z7690 u108 108),Z3613,Z3613⟩⟩,⟨⟨Z927,(R (R Z5121 u14 14) u78 78),Z927,Z927⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6138 u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2614 113),(R (R Z7001 u99 99) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3868,(R (R Z7797 u104 104) u108 108),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4231,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1128,Z5317,Z1128,Z1128⟩,⟨(R u103 Z2023 103),(R Z6506 u108 108),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2997,(R Z7272 u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4753 u14 14) u78 78),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1359,Z5521,Z1359,Z1359⟩,⟨(R Z2264 u12 12),Z6654,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3339,(R (R Z7532 u99 99) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4887,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1498 93),Z6006,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2510 113),(R Z6840 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3651,(R Z7713 u108 108),Z3651,Z3651⟩⟩,⟨⟨Z970,(R (R Z5148 u14 14) u78 78),Z970,Z970⟩,⟨Z1756,Z6216,Z1756,Z1756⟩,⟨Z2731,Z7029,Z2731,Z2731⟩,⟨(R (R Z3980 u14 14) u78 78),(R Z7830 u108 108),(R (R Z3980 u14 14) u78 78),(R (R Z3980 u14 14) u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3991,Z7846,(R u1 Z5 1)⟩,⟨Z984,(R (R Z5158 u14 14) u78 78),Z984,Z984⟩,⟨Z1763,Z6244,Z1763,Z1763⟩,⟨Z2754,(R Z7061 u108 108),Z2754,Z2754⟩⟩,⟨⟨Z164,Z4256,Z164,Z164⟩,⟨(R Z1143 u88 88),Z5328,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),Z6516,(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7307,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4758 u14 14) u78 78),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1370,Z5533,Z1370,Z1370⟩,⟨(R u109 Z2313 109),Z6668,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3355,(R (R Z7539 u104 104) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z5061 u14 14) u78 78),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1504 29),Z6016,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2515 113),(R (R Z6849 u99 99) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3690,Z7721,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4130 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1001 24),Z5203,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1829,Z6362,Z1829,Z1829⟩,⟨Z2785,Z7122,Z2785,Z2785⟩⟩,⟨⟨Z190,Z4318,Z190,Z190⟩,⟨(R Z1199 u88 88),Z5354,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2128 109),Z6550,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z3061 60),Z7351,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4785,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1411,Z5633,Z1411,Z1411⟩,⟨(R u45 Z2330 45),(R Z6708 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3465,(R Z7565 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z776,(R (R Z5082 u14 14) u78 78),Z776,Z776⟩,⟨(R u29 Z1564 29),Z6058,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2532 49),Z6903,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3758,(R (R Z7747 u64 64) u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4150 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1030,Z5230,Z1030,Z1030⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z6400 u64 64),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),(R Z7156 u108 108),(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨Z285,Z4444,Z285,Z285⟩,⟨(R u93 Z1281 93),Z5401,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2186 u108 108),(R Z6586 u99 99),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7385,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z499 76),Z4815,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u76 Z1442 76),Z5754,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2386 45),Z6746,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3546,(R Z7613 u108 108),Z3546,Z3546⟩⟩,⟨⟨Z894,(R (R Z5105 u14 14) u78 78),Z894,Z894⟩,⟨(R u80 Z1638 80),Z6094,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2579 49),Z6982,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3813,(R (R Z7774 u99 99) u104 104),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4183 u14 14) u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1088 93),Z5272,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1956,Z6438,Z1956,Z1956⟩,⟨Z2978,Z7224,Z2978,Z2978⟩⟩,⟨⟨(R Z322 u39 39),Z4566,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1344,Z5459,Z1344,Z1344⟩,⟨(R Z2241 u99 99),(R Z6624 u104 104),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3317,(R Z7514 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z546 76),Z4844,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1487 93),Z5980,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u80 Z2477 80),Z6813,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3620,(R (R Z7698 u99 99) u108 108),Z3620,Z3620⟩⟩,⟨⟨Z933,(R (R Z5129 u14 14) u78 78),Z933,Z933⟩,⟨Z1725,(R Z6168 u64 64),Z1725,Z1725⟩,⟨(R Z2651 u56 56),(R (R Z7009 u104 104) u108 108),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3877,(R (R (R Z7802 u64 64) u104 104) u108 108),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4002,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z989,(R (R Z5172 u14 14) u78 78),Z989,Z989⟩,⟨(R Z1791 u39 39),(R Z6260 u99 99),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u120 Z2764 120),Z7085,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u76 Z172 76),Z4270,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1147 u88 88),Z5333,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2045,Z6526,Z2045,Z2045⟩,⟨Z3041,(R Z7312 u104 104),Z3041,Z3041⟩⟩,⟨⟨Z357,(R (R Z4763 u14 14) u78 78),Z357,Z357⟩,⟨Z1384,Z5542,Z1384,Z1384⟩,⟨(R u109 Z2317 109),Z6678,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3375,(R Z7543 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5066 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1527 93),Z6024,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2519 113),(R Z6857 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3710,(R Z7732 u64 64),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4135 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1005,Z5211,Z1005,Z1005⟩,⟨Z1833,(R Z6370 u104 104),Z1833,Z1833⟩,⟨(R u120 (R u103 Z2816 103) 120),(R Z7127 u64 64),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4334,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1206 24),Z5364,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2152,Z6562,Z2152,Z2152⟩,⟨(R u60 Z3068 60),Z7360,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4790,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1415,Z5654,Z1415,Z1415⟩,⟨(R u45 Z2335 45),Z6720,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3491,(R Z7581 u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z5089 u14 14) u78 78),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z6066 u99 99),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2552 113),Z6921,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3762,(R Z7751 u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4156 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1037 u88 88),Z5242,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u109 Z1905 109),Z6412,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2928 113),(R Z7169 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4492,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1293 93),Z5422,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2197,(R Z6594 u99 99),Z2197,Z2197⟩,⟨Z3206,Z7490,Z3206,Z3206⟩⟩,⟨⟨Z512,Z4824,Z512,Z512⟩,⟨Z1450,Z5772,Z1450,Z1450⟩,⟨(R u109 Z2409 109),Z6795,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3575,Z7620,Z3575,Z3575⟩⟩,⟨⟨Z920,(R (R Z5110 u14 14) u78 78),Z920,Z920⟩,⟨(R u80 Z1648 80),Z6106,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2589 49),Z6989,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3824,(R (R Z7778 u99 99) u108 108),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4194,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1099 24),Z5293,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R Z1971 u104 104),(R Z6448 u64 64),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2990,Z7245,Z2990,Z2990⟩⟩,⟨⟨Z329,Z4650,Z329,Z329⟩,⟨Z1351,Z5474,Z1351,Z1351⟩,⟨Z2247,(R Z6634 u108 108),Z2247,Z2247⟩,⟨Z3321,Z7519,Z3321,Z3321⟩⟩,⟨⟨Z555,Z4859,Z555,Z555⟩,⟨(R u93 Z1491 93),Z5992,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2493 49),(R Z6831 u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3639,(R (R Z7705 u104 104) u108 108),Z3639,Z3639⟩⟩,⟨⟨Z957,(R (R Z5136 u14 14) u78 78),Z957,Z957⟩,⟨Z1736,Z6194,Z1736,Z1736⟩,⟨(R u120 Z2667 120),(R Z7014 u104 104),(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3881,(R Z7810 u104 104),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4012,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z993,(R (R Z5181 u14 14) u78 78),Z993,Z993⟩,⟨Z1821,Z6278,Z1821,Z1821⟩,⟨(R u120 Z2773 120),Z7089,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u76 Z178 76),Z4276,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u24 Z1158 24),Z5340,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R Z2055 u39 39) u56 56),(R Z6534 u99 99),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7325 u108 108),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u24 Z365 24),Z4770,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1396,Z5575,Z1396,Z1396⟩,⟨(R u109 Z2321 109),Z6684,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3413,(R Z7547 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z5073 u14 14) u78 78),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1533 93),Z6032,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2524 49),(R Z6863 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3726,(R Z7736 u99 99),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4139 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1009,Z5216,Z1009,Z1009⟩,⟨Z1837,Z6380,Z1837,Z1837⟩,⟨(R u120 (R u103 Z2823 103) 120),(R Z7139 u99 99),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R u65 Z233 65),Z4370,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1213 24),Z5375,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2170,(R (R Z6570 u99 99) u104 104),Z2170,Z2170⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7370 u104 104) u108 108),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z455,Z4799,Z455,Z455⟩,⟨(R u60 Z1422 60),Z5693,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2358 109),Z6725,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3498,Z7586,Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5093 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1582 93),(R Z6074 u108 108),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2556 113),Z6948,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3767,Z7756,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4165 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1041 u88 88),Z5253,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u109 Z1917 109),(R Z6420 u104 104),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2942,Z7204,Z2942,Z2942⟩⟩,⟨⟨(R Z298 u78 78),Z4534,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1309,Z5433,Z1309,Z1309⟩,⟨Z2210,(R (R Z6602 u104 104) u108 108),Z2210,Z2210⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7494 u108 108),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z535 u12 12),Z4831,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R Z1461 u124 124),Z5954,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6801,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3589,(R Z7631 u64 64),Z3589,Z3589⟩⟩,⟨⟨Z924,(R (R Z5117 u14 14) u78 78),Z924,Z924⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6132,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2603 113),(R Z6994 u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3860,(R Z7784 u99 99),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4219,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1114,Z5314,Z1114,Z1114⟩,⟨Z1975,(R Z6500 u99 99),Z1975,Z1975⟩,⟨(R Z2994 u124 124),(R Z7259 u99 99),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u103 Z335 103),Z4704,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1356,Z5514,Z1356,Z1356⟩,⟨(R u60 Z2254 60),(R Z6644 u108 108),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3328,(R Z7523 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4866,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1495 93),(R Z6000 u104 104),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2506 113),Z6837,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3645,(R Z7709 u104 104),Z3645,Z3645⟩⟩,⟨⟨Z967,(R (R Z5142 u14 14) u78 78),Z967,Z967⟩,⟨Z1753,Z6210,Z1753,Z1753⟩,⟨(R u49 Z2682 49),(R Z7020 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3886,(R Z7821 u108 108),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4122 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z997,Z5195,Z997,Z997⟩,⟨Z1825,Z6350,Z1825,Z1825⟩,⟨Z2777,(R Z7106 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u76 Z184 76),Z4294,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z1195 u88 88),Z5345,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2115 109),(R Z6542 u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z3054 60),(R Z7345 u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z380,Z4775,Z380,Z380⟩,⟨Z1407,Z5601,Z1407,Z1407⟩,⟨(R u109 Z2325 109),Z6694,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3427,Z7554,Z3427,Z3427⟩⟩,⟨⟨Z750,(R (R Z5077 u14 14) u78 78),Z750,Z750⟩,⟨(R u29 Z1554 29),Z6046,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2528 49),Z6887,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3738,(R (R Z7741 u104 104) u108 108),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4145 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,Z5225,Z1023,Z1023⟩,⟨Z1860,Z6388,Z1860,Z1860⟩,⟨(R u120 Z2877 120),(R Z7146 u104 104),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z270,Z4400,Z270,Z270⟩,⟨(R (R u24 Z1224 24) u56 56),Z5384,(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨Z2182,(R Z6578 u99 99),Z2182,Z2182⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7378 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),Z4803,(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R u60 Z1431 60),Z5719,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R Z2381 u78 78),Z6737,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3505,(R Z7599 u99 99),Z3505,Z3505⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5100 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1604 u127 127),Z6084,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2575,Z6953,Z2575,Z2575⟩,⟨Z3794,(R (R (R Z7769 u99 99) u104 104) u108 108),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4170 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1076 93),Z5262,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1940,Z6428,Z1940,Z1940⟩,⟨(R u60 Z2958 60),Z7209,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z305,Z4554,Z305,Z305⟩,⟨Z1335,Z5448,Z1335,Z1335⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z6610 u104 104),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R u120 Z3304 120),Z7499,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u76 Z541 76),Z4839,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5966,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6808,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3614,Z7692,Z3614,Z3614⟩⟩,⟨⟨Z928,(R (R Z5122 u14 14) u78 78),Z928,Z928⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6142 u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2616 113),(R (R Z7002 u99 99) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3873,(R (R Z7798 u104 104) u108 108),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z141,Z4232,Z141,Z141⟩,⟨Z1138,Z5318,Z1138,Z1138⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),(R Z6508 u108 108),(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨(R Z2998 u124 124),(R Z7275 u108 108),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4754 u14 14) u78 78),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1360,Z5522,Z1360,Z1360⟩,⟨(R u45 Z2297 45),Z6656,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3341,(R Z7533 u99 99),Z3341,Z3341⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z5057 u14 14) u78 78),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1499 93),Z6008,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2511 113),(R Z6841 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3652,(R Z7714 u108 108),Z3652,Z3652⟩⟩,⟨⟨Z971,(R (R Z5150 u14 14) u78 78),Z971,Z971⟩,⟨Z1759,Z6220,Z1759,Z1759⟩,⟨Z2734,Z7039,Z2734,Z2734⟩,⟨Z3984,(R (R Z7831 u64 64) u108 108),Z3984,Z3984⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3994,(R Z7848 u64 64),(R u1 Z8 1)⟩,⟨Z985,(R (R Z5159 u14 14) u78 78),Z985,Z985⟩,⟨(R Z1787 u39 39),Z6250,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2757 u56 56),Z7066,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z165 u12 12),Z4258,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1144 u88 88),Z5329,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 (R Z2029 u99 99) 103),Z6518,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7309,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z347,(R (R Z4759 u14 14) u78 78),Z347,Z347⟩,⟨Z1380,Z5535,Z1380,Z1380⟩,⟨(R u109 Z2314 109),(R Z6672 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3357,(R Z7540 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z5062 u14 14) u78 78),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1505 29),Z6018,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2516 113),(R Z6850 u99 99),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3691,Z7725,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4131 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1002 24),Z5206,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1830,Z6364,Z1830,Z1830⟩,⟨Z2787,Z7124,Z2787,Z2787⟩⟩,⟨⟨Z194,Z4322,Z194,Z194⟩,⟨(R u24 Z1202 24),Z5356,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2136,Z6552,Z2136,Z2136⟩,⟨(R u60 Z3062 60),(R Z7353 u99 99),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z406,Z4787,Z406,Z406⟩,⟨Z1412,Z5638,Z1412,Z1412⟩,⟨(R u45 Z2331 45),(R Z6712 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3467,Z7578,Z3467,Z3467⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z5083 u14 14) u78 78),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u29 Z1565 29),Z6060,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2549 113),Z6906,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3759,(R Z7748 u108 108),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4151 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1031,Z5233,Z1031,Z1031⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),Z6406,(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,⟨(R u49 Z2895 49),Z7161,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z286,Z4464,Z286,Z286⟩,⟨(R u93 Z1286 93),Z5410,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2187,(R Z6588 u99 99),Z2187,Z2187⟩,⟨Z3195,Z7386,Z3195,Z3195⟩⟩,⟨⟨(R u76 Z500 76),Z4816,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1444,Z5755,Z1444,Z1444⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6747 u64 64),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3547,(R Z7615 u108 108),Z3547,Z3547⟩⟩,⟨⟨Z904,(R (R Z5106 u14 14) u78 78),Z904,Z904⟩,⟨Z1639,Z6096,Z1639,Z1639⟩,⟨(R u49 Z2586 49),(R Z6984 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3816,(R (R (R Z7775 u64 64) u99 99) u104 104),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4184 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1091,Z5280,Z1091,Z1091⟩,⟨Z1957,Z6440,Z1957,Z1957⟩,⟨Z2979,(R Z7240 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R Z323 u39 39),Z4568,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1347,Z5464,Z1347,Z1347⟩,⟨Z2243,(R (R Z6628 u64 64) u104 104),Z2243,Z2243⟩,⟨Z3318,(R Z7515 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z547 76),Z4852,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1488 93),Z5986,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6815,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3632,(R Z7699 u99 99),Z3632,Z3632⟩⟩,⟨⟨Z934,(R (R Z5131 u14 14) u78 78),Z934,Z934⟩,⟨Z1733,Z6180,Z1733,Z1733⟩,⟨(R u120 Z2660 120),(R Z7010 u104 104),(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3878,(R Z7803 u104 104),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4003,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z990 24),(R (R Z5173 u14 14) u78 78),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1818,(R Z6268 u108 108),Z1818,Z1818⟩,⟨Z2770,(R Z7086 u99 99),Z2770,Z2770⟩⟩,⟨⟨Z174,Z4272,Z174,Z174⟩,⟨Z1148,Z5334,Z1148,Z1148⟩,⟨Z2048,Z6528,Z2048,Z2048⟩,⟨Z3045,(R Z7313 u108 108),Z3045,Z3045⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4766 u14 14) u78 78),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1385,Z5544,Z1385,Z1385⟩,⟨(R u109 Z2318 109),Z6680,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3382,(R Z7544 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5067 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1528 93),(R Z6026 u64 64),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2521 113),(R Z6860 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3718,(R (R Z7733 u99 99) u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4136 u14 14) u78 78),Z35,Z35⟩,⟨(R u24 Z1006 24),Z5212,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1834,(R Z6372 u104 104),Z1834,Z1834⟩,⟨(R u120 Z2817 120),(R Z7129 u104 104),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4336,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1207 24),Z5366,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2156,Z6564,Z2156,Z2156⟩,⟨(R u60 Z3072 60),(R (R Z7362 u99 99) u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4792,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1417 60),Z5656,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2337 45),(R Z6722 u99 99),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3493,Z7582,Z3493,Z3493⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z5090 u14 14) u78 78),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6068 u99 99),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2553 113),(R Z6924 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3763,(R Z7752 u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4162 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1038 u88 88),Z5245,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z1906 109),(R Z6414 u99 99),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2933 113),Z7174,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4518,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 Z1299 93),Z5424,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2198,(R Z6596 u99 99),Z2198,Z2198⟩,⟨Z3207,Z7491,Z3207,Z3207⟩⟩,⟨⟨Z531,Z4827,Z531,Z531⟩,⟨(R u76 Z1451 76),Z5800,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6798 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3578,Z7621,Z3578,Z3578⟩⟩,⟨⟨Z921,(R (R Z5113 u14 14) u78 78),Z921,Z921⟩,⟨(R u80 Z1651 80),Z6118,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2590 49),(R Z6991 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3825,(R (R Z7779 u99 99) u108 108),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4200,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1107 24),Z5296,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1972 u104 104),Z6494,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2991,Z7246,Z2991,Z2991⟩⟩,⟨⟨(R u103 Z330 103),Z4652,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1353,Z5475,Z1353,Z1353⟩,⟨(R u60 Z2248 60),(R Z6636 u108 108),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3323,Z7520,Z3323,Z3323⟩⟩,⟨⟨Z557,Z4861,Z557,Z557⟩,⟨(R u93 Z1492 93),(R Z5994 u99 99),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2495 49),(R Z6832 u108 108),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3641,(R Z7706 u104 104),Z3641,Z3641⟩⟩,⟨⟨Z959,(R (R Z5138 u14 14) u78 78),Z959,Z959⟩,⟨Z1749,Z6196,Z1749,Z1749⟩,⟨Z2670,(R (R Z7015 u64 64) u104 104),Z2670,Z2670⟩,⟨Z3882,(R Z7815 u104 104),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4016,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z994 24),(R (R Z5185 u14 14) u78 78),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1822,Z6280,Z1822,Z1822⟩,⟨(R u120 Z2774 120),Z7091,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z180,Z4280,Z180,Z180⟩,⟨Z1186,Z5341,Z1186,Z1186⟩,⟨Z2083,(R Z6536 u99 99),Z2083,Z2083⟩,⟨(R Z3049 u124 124),Z7326,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z366,Z4771,Z366,Z366⟩,⟨Z1401,Z5579,Z1401,Z1401⟩,⟨(R u109 Z2322 109),(R Z6688 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3417,(R Z7549 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z5074 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1535 93),Z6034,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2525 49),(R (R Z6868 u64 64) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3729,(R Z7738 u99 99),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4140 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1017,Z5220,Z1017,Z1017⟩,⟨Z1838,Z6382,Z1838,Z1838⟩,⟨(R u120 Z2867 120),(R Z7143 u99 99),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z244,Z4374,Z244,Z244⟩,⟨(R u24 Z1215 24),Z5376,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2171,(R (R Z6572 u99 99) u104 104),Z2171,Z2171⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7375 u104 104),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z459,Z4800,Z459,Z459⟩,⟨Z1424,Z5708,Z1424,Z1424⟩,⟨(R u109 Z2360 109),Z6728,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3500,(R Z7587 u64 64),Z3500,Z3500⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5095 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1590 93),Z6078,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2557 113),(R Z6950 u99 99),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3771,Z7757,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4166 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1042,Z5258,Z1042,Z1042⟩,⟨Z1924,(R Z6422 u108 108),Z1924,Z1924⟩,⟨Z2946,(R Z7206 u99 99),Z2946,Z2946⟩⟩,⟨⟨(R Z299 u78 78),Z4536,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1321,Z5434,Z1321,Z1321⟩,⟨Z2212,(R (R Z6604 u104 104) u108 108),Z2212,Z2212⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7495,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z536 u12 12),Z4833,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1468 29),Z5956,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2435,Z6803,Z2435,Z2435⟩,⟨Z3591,(R Z7688 u99 99),Z3591,Z3591⟩⟩,⟨⟨Z925,(R (R Z5118 u14 14) u78 78),Z925,Z925⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6134 u99 99),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2605 113),Z6995,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3861,(R Z7785 u99 99),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4220,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1120,Z5315,Z1120,Z1120⟩,⟨(R Z1976 u104 104),(R Z6502 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2995 u124 124),(R (R Z7265 u104 104) u108 108),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4751 u14 14) u78 78),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1357,Z5516,Z1357,Z1357⟩,⟨(R u60 Z2256 60),(R Z6648 u108 108),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3331,(R Z7524 u108 108),Z3331,Z3331⟩⟩,⟨⟨(R u76 Z593 76),Z4870,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1496 93),(R Z6002 u108 108),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2508 113),(R Z6838 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3647,(R Z7710 u104 104),Z3647,Z3647⟩⟩,⟨⟨Z968,(R (R Z5143 u14 14) u78 78),Z968,Z968⟩,⟨Z1754,Z6212,Z1754,Z1754⟩,⟨(R u113 Z2708 113),(R (R Z7021 u64 64) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨(R (R Z3978 u14 14) u78 78),(R Z7824 u108 108),(R (R Z3978 u14 14) u78 78),(R (R Z3978 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4123 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z998,Z5196,Z998,Z998⟩,⟨Z1826,Z6352,Z1826,Z1826⟩,⟨Z2778,Z7118,Z2778,Z2778⟩⟩,⟨⟨(R u76 Z185 76),Z4296,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1196 u88 88),Z5347,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2116 109),(R Z6544 u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z3055 60),(R Z7346 u108 108),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u80 Z381 80),Z4777,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1408,Z5603,Z1408,Z1408⟩,⟨(R u109 Z2326 109),Z6696,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3460,Z7555,Z3460,Z3460⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z5078 u14 14) u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1555 29),Z6048,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2529 49),(R Z6893 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3739,(R Z7742 u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4146 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1024,Z5226,Z1024,Z1024⟩,⟨(R (R (R Z1865 u99 99) u104 104) u108 108),Z6392,(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R (R Z1865 u99 99) u104 104) u108 108)⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R Z7150 u104 104),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z276,Z4404,Z276,Z276⟩,⟨(R (R u24 Z1226 24) u56 56),Z5388,(R (R u24 Z1226 24) u56 56),(R (R u24 Z1226 24) u56 56)⟩,⟨(R Z2183 u108 108),(R Z6580 u99 99),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3158,(R Z7380 u108 108),Z3158,Z3158⟩⟩,⟨⟨(R u76 Z488 76),Z4804,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1434 u12 12),Z5732,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨Z2382,(R Z6739 u99 99),Z2382,Z2382⟩,⟨Z3506,(R Z7603 u99 99),Z3506,Z3506⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5102 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1606,Z6086,Z1606,Z1606⟩,⟨(R u49 Z2576 49),Z6957,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3799,(R (R Z7770 u99 99) u104 104),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4171 u14 14) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1077 93),Z5263,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1943,Z6430,Z1943,Z1943⟩,⟨(R u60 Z2959 60),(R Z7214 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z308,Z4556,Z308,Z308⟩,⟨Z1341,Z5449,Z1341,Z1341⟩,⟨(R Z2238 u108 108),(R Z6612 u104 104),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u120 Z3305 120),(R Z7500 u64 64),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u76 Z542 76),Z4840,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1484 93),Z5974,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6810 u104 104),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3615,Z7694,Z3615,Z3615⟩⟩,⟨⟨Z930,(R (R Z5125 u14 14) u78 78),Z930,Z930⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6146,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2626 u99 99),(R Z7003 u99 99),(R Z2626 u99 99),(R Z2626 u99 99)⟩,⟨Z3874,(R (R Z7799 u104 104) u108 108),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z147,Z4247,Z147,Z147⟩,⟨Z1139,Z5320,Z1139,Z1139⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),Z6510,(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨Z2999,Z7280,Z2999,Z2999⟩⟩,⟨⟨Z343,(R (R Z4755 u14 14) u78 78),Z343,Z343⟩,⟨Z1363,Z5526,Z1363,Z1363⟩,⟨(R u45 Z2298 45),Z6658,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3351,(R Z7534 u99 99),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z5058 u14 14) u78 78),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1500,Z6010,Z1500,Z1500⟩,⟨(R u113 Z2512 113),Z6842,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3656,(R Z7715 u108 108),Z3656,Z3656⟩⟩,⟨⟨Z979,(R (R Z5151 u14 14) u78 78),Z979,Z979⟩,⟨Z1760,Z6224,Z1760,Z1760⟩,⟨Z2742,Z7042,Z2742,Z2742⟩,⟨Z3986,Z7835,Z3986,Z3986⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31683 ok31683)
