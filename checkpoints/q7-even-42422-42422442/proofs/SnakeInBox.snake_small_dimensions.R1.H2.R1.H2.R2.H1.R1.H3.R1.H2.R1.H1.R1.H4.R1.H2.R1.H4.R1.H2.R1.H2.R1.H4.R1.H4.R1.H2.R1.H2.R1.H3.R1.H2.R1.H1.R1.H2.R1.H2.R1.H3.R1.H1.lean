import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s27030 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 57349) (lf 57349)) (node (lf 11142112669538808283150) (lf 9297978763947629002798) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1504262754050588686) (lf 882780299661443080) (lf 1504262754050588686) (lf 1504262754050588686)) (lf 1144046262788374702)) (node (node (lf 145140366778372) (lf 16107462768) (lf 145140366778372) (lf 145140366778372)) (node (lf 93696104730989123407855638) (lf 1117010368754532424) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951430) (lf 1153022669609173012) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 9298276040563618513108)) (node (node (lf 3691175955) (lf 16644595808) (lf 3691175955) (lf 3691175955)) (node (lf 12819292335) (lf 137998642118676) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 936838888352776228) (lf 1990891) (lf 1990891)) (lf 114852565098911132447113276)) (node (node (lf 100617059360903) (lf 17046683712) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166948361) (lf 140749837393976) (lf 48933166948361) (lf 48933166948361)) (node (lf 136905372803273) (lf 1153052358839484472) (lf 136905372803273) (lf 136905372803273)) (lf 3490079))) (node (node (node (lf 7158066364012550996100) (lf 3342697) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8781505959783715618958) (lf 1144013269854847028) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16107839688) (lf 1098953083654438920) (lf 16107839688) (lf 16107839688)) (lf 132507192074417)) (node (node (lf 13624270987) (lf 900818886352863267) (lf 13624270987) (lf 13624270987)) (node (lf 171528109367350) (lf 9372026969911710318676) (lf 171528109367350) (lf 171528109367350)) (node (lf 1827037) (lf 7674584207470803320854) (lf 1827037) (lf 1827037)) (lf 140204444672243)) (node (node (lf 1237129) (lf 116559775957036) (lf 1237129) (lf 1237129)) (node (lf 1630403) (lf 1130537656955863062) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 1107982276497424422) (lf 16443580645) (lf 16443580645)) (lf 9445881521099734106334)) (node (node (lf 15637880997) (lf 117661971955796) (lf 15637880997) (lf 15637880997)) (node (lf 1044945627757707400) (lf 1130533262130511942) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68726792478765) (lf 1071964470836396100) (lf 68726792478765) (lf 68726792478765)) (lf 3457325))) (node (node (node (lf 13221601413) (lf 3219847) (lf 13221601413) (lf 13221601413)) (node (lf 8929043885775664726162) (lf 1117002670965063734) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51133264076869) (lf 828739303156154380) (lf 51133264076869) (lf 51133264076869)) (lf 9445818463007429755056)) (node (node (lf 3154239495) (lf 16643547200) (lf 3154239495) (lf 3154239495)) (node (lf 1548459) (lf 137997836812296) (lf 1548459) (lf 1548459)) (node (lf 8389369941) (lf 140747555405846) (lf 8389369941) (lf 8389369941)) (lf 9372063017957968232630)) (node (node (lf 319523) (lf 16644423726) (lf 319523) (lf 319523)) (node (lf 8412670172896167502018) (lf 138000521805862) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986798663) (lf 1107986675215024184) (lf 7986798663) (lf 7986798663)) (lf 3187075)) (node (node (lf 11611234443) (lf 138554572243056) (lf 11611234443) (lf 11611234443)) (node (lf 59928551661581) (lf 17181925464) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091565) (lf 1153052359779008582) (lf 139104396091565) (lf 139104396091565)) (lf 3350935))) (node (node (node (lf 10134560903) (lf 11678277678) (lf 10134560903) (lf 10134560903)) (node (lf 103915996881045) (lf 954875276826345536) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002017000365523092) (lf 9076536752677232869390) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139104933028083)) (node (node (lf 1220755) (lf 116561319559252) (lf 1220755) (lf 1220755)) (node (lf 1548469) (lf 738668412469018638) (lf 1548469) (lf 1548469)) (node (lf 843877) (lf 7674674287159932289060) (lf 843877) (lf 843877)) (lf 1121531563521933496)) (node (node (lf 12148056197) (lf 112162400469046) (lf 12148056197) (lf 12148056197)) (node (lf 1035945575395639430) (lf 16845766744) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1621357445551800420) (lf 135251742343256) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3293449)) (node (node (lf 97318390243469) (lf 1144008871808335916) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793800333) (lf 1152999579059339272) (lf 121509793800333) (lf 121509793800333)) (lf 7584210991) (lf 3342663)))) (node (node (node (node (lf 286739) (lf 3490145) (lf 286739) (lf 286739)) (node (lf 97318524477583) (lf 7822320302841473335342) (lf 97318524477583) (lf 97318524477583)) (node (lf 7583965261) (lf 891787498916200456) (lf 7583965261) (lf 7583965261)) (lf 62129856946281)) (node (node (lf 1122437) (lf 2031683) (lf 1122437) (lf 1122437)) (node (lf 135801968418983) (lf 9298239987019668127816) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553853078) (lf 1153029266679037972) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 9298262528114529304756)) (node (node (lf 5838921751) (lf 1135039055815114819) (lf 5838921751) (lf 5838921751)) (node (lf 1441187619047702584) (lf 1130538756333289492) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876069) (lf 9002947946860493013028) (lf 1876069) (lf 1876069)) (lf 9445872513900345131196)) (node (node (lf 11208532105) (lf 13422559304) (lf 11208532105) (lf 11208532105)) (node (lf 57729796874249) (lf 936856482887630916) (lf 57729796874249) (lf 57729796874249)) (node (lf 9150666052579048063176) (lf 8560181070686570725444) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3227941))) (node (node (node (lf 2483101701) (lf 3457393) (lf 2483101701) (lf 2483101701)) (node (lf 16174686383) (lf 9371846808334429126708) (lf 16174686383) (lf 16174686383)) (node (lf 7718232147) (lf 9076861008551869251592) (lf 7718232147) (lf 7718232147)) (lf 141303419347177)) (node (node (lf 1207006482449645572) (lf 136351522775092) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1515703) (lf 1130480481410842632) (lf 1515703) (lf 1515703)) (node (lf 1827027) (lf 7305658333195195957270) (lf 1827027) (lf 1827027)) (lf 140204444672215)) (node (node (lf 1515669) (lf 16644407340) (lf 1515669) (lf 1515669)) (node (lf 46734412161093) (lf 138000521789476) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 882796792335859750) (lf 15906676933) (lf 15906676933)) (lf 9408965512754617893054)) (node (node (lf 15637815433) (lf 138552693194836) (lf 15637815433) (lf 15637815433)) (node (lf 630859) (lf 140754334302278) (lf 630859) (lf 630859)) (node (lf 68726792429613) (lf 1153049061109858372) (lf 68726792429613) (lf 68726792429613)) (lf 3506479))) (node (node (node (lf 7231862348606289805445) (lf 3441021) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 64325255864357) (lf 9298077847537477845046) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327672045637) (lf 9076861010750892507148) (lf 64327672045637) (lf 64327672045637)) (lf 16577896691)) (node (node (lf 95667109314694) (lf 954873085252239432) (lf 95667109314694) (lf 95667109314694)) (node (lf 2056383) (lf 1130537656016338952) (lf 2056383) (lf 2056383)) (node (lf 1810645) (lf 7305658340891777351716) (lf 1810645) (lf 1810645)) (lf 141303956300021)) (node (node (lf 1400995) (lf 12080119860) (lf 1400995) (lf 1400995)) (node (lf 8412670172895966150788) (lf 1130517866820010022) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577798375) (lf 107763951403076) (lf 16577798375) (lf 16577798375)) (lf 3285391)) (node (node (lf 1417261) (lf 139654889193596) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 1130538761970434152) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307497500845) (lf 140751447720016) (lf 130307497500845) (lf 130307497500845)) (lf 3506497))) (node (node (node (lf 11208351879) (lf 1335360) (lf 11208351879) (lf 11208351879)) (node (lf 9002857885867424759956) (lf 1080980466318344256) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426915254343) (lf 8781587005880947834894) (lf 65426915254343) (lf 65426915254343)) (lf 139104664576181)) (node (node (lf 14295408787) (lf 136353670520916) (lf 14295408787) (lf 14295408787)) (node (lf 2072765) (lf 1130504671069667342) (lf 2072765) (lf 2072765)) (node (lf 942183) (lf 7305793448880598712356) (lf 942183) (lf 942183)) (lf 1024123)) (node (node (lf 125905692565637) (lf 131953610063926) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259987013) (lf 138005085290612) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621357445551784008) (lf 140753461706862) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 3522835)) (node (node (lf 130303739076749) (lf 9371900847131911159852) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 1153003977105915912) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8523735143) (lf 3359055)))) (node (node (node (node (lf 1204357) (lf 3195235) (lf 1204357) (lf 1204357)) (node (lf 96218744414351) (lf 8855355985369596788782) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750395977) (lf 9076689871766028861448) (lf 53331750395977) (lf 53331750395977)) (lf 1657386792662171728)) (node (node (lf 1006739467) (lf 16912449603) (lf 1006739467) (lf 1006739467)) (node (lf 9076653869361651925158) (lf 1117009269511323724) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348809) (lf 1153035863748902932) (lf 53332287348809) (lf 53332287348809)) (lf 69826975260727)) (node (node (lf 12282159239) (lf 139654621323390) (lf 12282159239) (lf 12282159239)) (node (lf 175926223028280) (lf 138000521674774) (lf 175926223028280) (lf 175926223028280)) (node (lf 7047258149) (lf 1062939679261392932) (lf 7047258149) (lf 7047258149)) (lf 2089087)) (node (node (lf 15637815463) (lf 139651399532616) (lf 15637815463) (lf 15637815463)) (node (lf 110514274869385) (lf 1130533261996294212) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960523) (lf 9076689904751377694788) (lf 7449960523) (lf 7449960523)) (lf 3162407))) (node (node (node (lf 4630618117) (lf 3277173) (lf 4630618117) (lf 4630618117)) (node (lf 3691421747) (lf 1117009267900710964) (lf 3691421747) (lf 3691421747)) (node (lf 16309215443) (lf 675616915825278988) (lf 16309215443) (lf 16309215443)) (lf 132507057660081)) (node (node (lf 11610988683) (lf 954870335600754742) (lf 11610988683) (lf 11610988683)) (node (lf 16711622837) (lf 1130493675550572552) (lf 16711622837) (lf 16711622837)) (node (lf 2056403) (lf 140749300744214) (lf 2056403) (lf 2056403)) (lf 136905775308983)) (node (node (lf 1220749) (lf 100067235512366) (lf 1220749) (lf 1220749)) (node (lf 97926681079912863791333380) (lf 1130517866685792292) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 936839987864404006) (lf 15369543845) (lf 15369543845)) (lf 141304224751857)) (node (node (lf 1044936279761125512) (lf 16644751446) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 13758980235) (lf 1130534362313244752) (lf 13758980235) (lf 13758980235)) (node (lf 132507057873069) (lf 8560226107782356140102) (lf 132507057873069) (lf 132507057873069)) (lf 3424567))) (node (node (node (lf 2617319431) (lf 3359103) (lf 2617319431) (lf 2617319431)) (node (lf 93091568025198314593337364) (lf 8855401025763917086774) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632852) (lf 6125057700878335901710) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16577880243)) (node (node (lf 1543675923) (lf 1135017068199903304) (lf 1543675923) (lf 1543675923)) (node (lf 1126004373065187498) (lf 1130494775330652172) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 17114587351) (lf 9076545771971115532324) (lf 17114587351) (lf 17114587351)) (lf 141303956299961)) (node (node (lf 55528894341157) (lf 117659824472116) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821732469624815622) (lf 1130534359494672422) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 108863463030854) (lf 16040911047) (lf 16040911047)) (lf 3350935)) (node (node (lf 11068532865973856059428) (lf 9297942734051098345516) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 130305886871749) (lf 140754334613612) (lf 130305886871749) (lf 130305886871749)) (node (lf 8855504637150434525356) (lf 140753058463832) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3195205))) (node (node (node (lf 13356032135) (lf 13423370312) (lf 13356032135) (lf 13356032135)) (node (lf 1499191) (lf 1135024762163740736) (lf 1499191) (lf 1499191)) (node (lf 65426781003799) (lf 6125057704176870785044) (lf 65426781003799) (lf 65426781003799)) (lf 139104933028021)) (node (node (lf 12147925125) (lf 1080981571400237142) (lf 12147925125) (lf 12147925125)) (node (lf 532543) (lf 1130485979774369812) (lf 532543) (lf 532543)) (node (lf 1892581) (lf 1153029267752779812) (lf 1892581) (lf 1892581)) (lf 2089211)) (node (node (lf 10847144912193109418018) (lf 13422362688) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 44535120453641) (lf 1130512370469748792) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835915977) (lf 882806687940509752) (lf 136904835915977) (lf 136904835915977)) (lf 3293461)) (node (node (lf 8707709976289488486540) (lf 1135043457082949676) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449747527) (lf 1153011673687425032) (lf 7449747527) (lf 7449747527)) (lf 140203907735783) (lf 3178841)))) (node (node (node (node (lf 1335431) (lf 3178857) (lf 1335431) (lf 1335431)) (node (lf 7010555477762724118670) (lf 7896026217641687826484) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132505178579145) (lf 1153035862943596552) (lf 132505178579145) (lf 132505178579145)) (lf 132507192107217)) (node (node (lf 9597722763) (lf 954857684640038947) (lf 9597722763) (lf 9597722763)) (node (lf 9076653868811560468630) (lf 1117024662674341964) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1549291054346977352) (lf 6125057705276382412822) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 69826975031351)) (node (node (lf 963870385950048390) (lf 100067101294636) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 581699) (lf 137998776336406) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 9076843009546522525732) (lf 7852564549) (lf 7852564549)) (lf 141304358953199)) (node (node (lf 12416589989) (lf 131955086458956) (lf 12416589989) (lf 12416589989)) (node (lf 114912455598217) (lf 140754334285892) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943819) (lf 8707800059272789360708) (lf 16040943819) (lf 16040943819)) (lf 3326247))) (node (node (node (lf 11074084997) (lf 3277175) (lf 11074084997) (lf 11074084997)) (node (lf 16308936883) (lf 954863182198341686) (lf 16308936883) (lf 16308936883)) (node (lf 1744981) (lf 738667310608580620) (lf 1744981) (lf 1744981)) (lf 9445818464107210014928)) (node (node (lf 13758734477) (lf 136352529563702) (lf 13758734477) (lf 13758734477)) (node (lf 499755) (lf 1130511267736879112) (lf 499755) (lf 499755)) (node (lf 6510321749) (lf 891795195497594902) (lf 6510321749) (lf 6510321749)) (lf 140204310323383)) (node (node (lf 19193643030) (lf 116559910174766) (lf 19193643030) (lf 19193643030)) (node (lf 125907840344261) (lf 1130534359360454692) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274567) (lf 1153055656166457382) (lf 7047274567) (lf 7047274567)) (lf 141304291885296)) (node (node (lf 3020251147) (lf 2031712) (lf 3020251147) (lf 3020251147)) (node (lf 59928820162635) (lf 138004547862616) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104396091621) (lf 1107994367903858758) (lf 139104396091621) (lf 139104396091621)) (lf 3309881))) (node (node (node (lf 2617434119) (lf 3473791) (lf 2617434119) (lf 2617434119)) (node (lf 134702322573461) (lf 1135043457754038326) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098999269653364932) (lf 7305649321597894688782) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 68727329415253)) (node (node (lf 945853788350218387) (lf 112156629106755) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 4094074925) (lf 1130537656284774412) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401323098192) (lf 96768029818916) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 136905641238713)) (node (node (lf 10773348927598900822020) (lf 138550545711156) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1035945575462789314) (lf 138001058758712) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15503777959) (lf 140751448440912) (lf 15503777959) (lf 15503777959)) (lf 3178761)) (node (node (lf 11068532865973856010252) (lf 1116992774689177644) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 130306155323589) (lf 140754334679156) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 9076870070726705397868) (lf 1957999) (lf 1957999)) (lf 3162439))) (node (node (node (lf 1188989884648439812) (lf 1335392) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 65424767508519) (lf 139654620758080) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804653068487) (lf 738671708655091732) (lf 135804653068487) (lf 135804653068487)) (lf 139104664461525)) (node (node (lf 14295408773) (lf 1135024766928781398) (lf 14295408773) (lf 14295408773)) (node (lf 8523341879) (lf 1130504671472320532) (lf 8523341879) (lf 8523341879)) (node (lf 1925351) (lf 8707755005684329529380) (lf 1925351) (lf 1925351)) (lf 14020088513050675347548)) (node (node (lf 11745419399) (lf 786496) (lf 11745419399) (lf 11745419399)) (node (lf 48933703852101) (lf 1130533261190987832) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175145189) (lf 1153035866164822072) (lf 16175145189) (lf 16175145189)) (lf 3359007)) (node (node (lf 61026049810471) (lf 7822239238048180518958) (lf 61026049810471) (lf 61026049810471)) (node (lf 7449698319) (lf 7305739390291907379208) (lf 7449698319) (lf 7449698319)) (lf 140203773452463) (lf 3359067))))) (node (node (node (node (node (lf 155653) (lf 3375457) (lf 155653) (lf 155653)) (node (lf 11142328850567594852366) (lf 9371765740242601426990) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1504262753647902734) (lf 8560172030501967134728) (lf 1504262753647902734) (lf 1504262753647902734)) (lf 1144046262788341934)) (node (node (lf 1122439) (lf 16107044931) (lf 1122439) (lf 1122439)) (node (lf 93696104730988573316399126) (lf 9298122893429356281928) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 999917328870719638) (lf 7305793440084505690132) (lf 999917328870719638) (lf 999917328870719638)) (lf 9298276040563618513076)) (node (node (lf 5838659603) (lf 138551552344160) (lf 5838659603) (lf 5838659603)) (node (lf 17114325175) (lf 1130531059751780372) (lf 17114325175) (lf 17114325175)) (node (lf 1925315) (lf 8560226089090658467876) (lf 1925315) (lf 1925315)) (lf 141304224719085)) (node (node (lf 127005875364007) (lf 112163608428616) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259970569) (lf 140754334187576) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712081641) (lf 1153055657374416952) (lf 16712081641) (lf 16712081641)) (lf 3522847))) (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (node (lf 8781505959233624260750) (lf 7896107282434980642868) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131955422757064) (lf 1107960283043397640) (lf 131955422757064) (lf 131955422757064)) (lf 141303419363537)) (node (node (lf 909820592747806859) (lf 900818892459933748) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 12416639157) (lf 1144050659022061652) (lf 12416639157) (lf 12416639157)) (node (lf 1810643) (lf 8560027923010472411158) (lf 1810643) (lf 1810643)) (lf 136905775538391)) (node (node (lf 1515671) (lf 117659287601196) (lf 1515671) (lf 1515671)) (node (lf 1663171) (lf 1130538756467507222) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 140749300875302) (lf 15638241477) (lf 15638241477)) (lf 9445881521099734106302)) (node (node (lf 15637717129) (lf 14227865684) (lf 15637717129) (lf 15637717129)) (node (lf 1044949476249747592) (lf 1130534361642156102) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 68727060930637) (lf 1098986069003272260) (lf 68727060930637) (lf 68727060930637)) (lf 3506477))) (node (node (node (lf 11074183301) (lf 3375485) (lf 11074183301) (lf 11074183301)) (node (lf 1482805) (lf 9298059833138968330294) (lf 1482805) (lf 1482805)) (node (lf 64327403610181) (lf 1153022669072302092) (lf 64327403610181) (lf 64327403610181)) (lf 1990771)) (node (node (lf 385039) (lf 138546787147840) (lf 385039) (lf 385039)) (node (lf 2056381) (lf 1130531058946473992) (lf 2056381) (lf 2056381)) (node (lf 8389369933) (lf 9076861016248450646038) (lf 8389369933) (lf 8389369933)) (lf 9150697582724241866934)) (node (node (lf 352291) (lf 138550143057966) (lf 352291) (lf 352291)) (node (lf 7822338331541218279556) (lf 1130504672680280102) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986798631) (lf 140749837828152) (lf 7986798631) (lf 7986798631)) (lf 3195139)) (node (node (lf 15772000427) (lf 139654083887216) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947140) (lf 1130533264412213352) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057627309) (lf 1153055658313941062) (lf 132507057627309) (lf 132507057627309)) (lf 3375425))) (node (node (node (lf 11208302727) (lf 12080930868) (lf 11208302727) (lf 11208302727)) (node (lf 134702322458773) (lf 136353132675136) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269653250196) (lf 936845489046421518) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 136905641320661)) (node (node (lf 12147925139) (lf 1080980466318344259) (lf 12147925139) (lf 12147925139)) (node (lf 16980091061) (lf 1130493675953225742) (lf 16980091061) (lf 16980091061)) (node (lf 942181) (lf 828752497295687716) (lf 942181) (lf 942181)) (lf 1153058410315186360)) (node (node (lf 15369412773) (lf 116560447045686) (lf 15369412773) (lf 15369412773)) (node (lf 1646665) (lf 138004279984232) (lf 1646665) (lf 1646665)) (node (lf 13282160193960349040712) (lf 17181311064) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3326217)) (node (node (lf 130304007577765) (lf 9298059827641410191404) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886822541) (lf 1153002877594271752) (lf 130305886822541) (lf 130305886822541)) (lf 8523735147) (lf 3391821)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403519221927) (lf 7896107279136445759534) (lf 131403519221927) (lf 131403519221927)) (node (lf 6510223433) (lf 8560181037701221892104) (lf 6510223433) (lf 6510223433)) (lf 62129856946257)) (node (node (lf 13490004101) (lf 2031811) (lf 13490004101) (lf 13490004101)) (node (lf 135802505322663) (lf 1135043458961997896) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798001593970114710) (lf 891794095985967124) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9298276040562678857908)) (node (node (lf 10256777044238822162438) (lf 1144046255204073539) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1441187619047702584) (lf 140754333892628) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315726437) (lf 9076734923155465437220) (lf 7315726437) (lf 7315726437)) (lf 9445872513900345000124)) (node (node (lf 15637733541) (lf 131954818023496) (lf 15637733541) (lf 15637733541)) (node (lf 57730333745161) (lf 1130517868833275972) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925227) (lf 8707755023276515573828) (lf 1925227) (lf 1925227)) (lf 3260709))) (node (node (node (lf 4630585349) (lf 3482023) (lf 4630585349) (lf 4630585349)) (node (lf 16174686381) (lf 7822338320538517733428) (lf 16174686381) (lf 16174686381)) (node (lf 14430150867) (lf 1153051256106614792) (lf 14430150867) (lf 14430150867)) (lf 132507057856721)) (node (node (lf 9887797121270128132100) (lf 136351521988660) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16711622839) (lf 1130481580922486792) (lf 16711622839) (lf 16711622839)) (node (lf 1827019) (lf 828759098526203926) (lf 1827019) (lf 1827019)) (lf 140204444672183)) (node (node (lf 12416360585) (lf 138550008840236) (lf 12416360585) (lf 12416360585)) (node (lf 55531042086981) (lf 1130504672546062372) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676901) (lf 1153029267886997542) (lf 15906676901) (lf 15906676901)) (lf 141304359002361)) (node (node (lf 15637880969) (lf 139652204838996) (lf 15637880969) (lf 15637880969)) (node (lf 7181279307) (lf 138002668650576) (lf 7181279307) (lf 7181279307)) (node (lf 68726792233005) (lf 9076861041537218084932) (lf 68726792233005) (lf 68726792233005)) (lf 3522863))) (node (node (node (lf 1105927) (lf 3473789) (lf 1105927) (lf 1105927)) (node (lf 64325255864341) (lf 9371864823832450269238) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135043605) (lf 1153055654421626892) (lf 64327135043605) (lf 64327135043605)) (lf 16443662547)) (node (node (lf 11678113930) (lf 963880277192015907) (lf 11678113930) (lf 11678113930)) (node (lf 1466539) (lf 1130538755527983112) (lf 1466539) (lf 1466539)) (node (lf 16980353229) (lf 7674593222366639472676) (lf 16980353229) (lf 16980353229)) (lf 136905775554793)) (node (node (lf 1466531) (lf 109963242962996) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 137999850078246) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 1044942877501489220) (lf 15638257863) (lf 15638257863)) (lf 3293443)) (node (node (lf 59926403964965) (lf 6715398563727063498796) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939109294114897932) (lf 140754334580840) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127393965) (lf 1153049061915164752) (lf 139104127393965) (lf 139104127393965)) (lf 3522881))) (node (node (node (lf 13355835527) (lf 548928) (lf 13355835527) (lf 13355835527)) (node (lf 9002839869819446395028) (lf 136353669611584) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106488855) (lf 1153035863346249742) (lf 48934106488855) (lf 48934106488855)) (lf 134706483601589)) (node (node (lf 1220741) (lf 1135023662652096579) (lf 1220741) (lf 1220741)) (node (lf 1564735) (lf 1130511268139532302) (lf 1564735) (lf 1564735)) (node (lf 843843) (lf 7674728330355460833316) (lf 843843) (lf 843843)) (lf 1040507)) (node (node (lf 8412526040113556504708) (lf 16644489270) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 138005219508342) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803303) (lf 140753864360052) (lf 136905372803303) (lf 136905372803303)) (lf 3178773)) (node (node (lf 130304812884109) (lf 1117010366875484204) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898132620) (lf 7231862342004387381256) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8523735087) (lf 3457359)))) (node (node (node (node (lf 1335429) (lf 3228003) (lf 1335429) (lf 1335429)) (node (lf 131403384971431) (lf 9298077843139431333934) (lf 131403384971431) (lf 131403384971431)) (node (lf 62127843418185) (lf 1153030365385375752) (lf 62127843418185) (lf 62127843418185)) (lf 1657386792527921232)) (node (node (lf 5033271307) (lf 17046986878) (lf 5033271307) (lf 5033271307)) (node (lf 9076653869361651925142) (lf 9298113888429124780108) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332425) (lf 140747421188116) (lf 53332287332425) (lf 53332287332425)) (lf 65428660084791)) (node (node (lf 14429642887) (lf 1144052852273938499) (lf 14429642887) (lf 14429642887)) (node (lf 175926223011896) (lf 1130504671606538262) (lf 175926223011896) (lf 175926223011896)) (node (lf 7852630117) (lf 1098968476817227812) (lf 7852630117) (lf 7852630117)) (lf 1720444884832141374)) (node (node (lf 12416508041) (lf 116561923440716) (lf 12416508041) (lf 12416508041)) (node (lf 128107132035271) (lf 1130534361507938372) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040960235) (lf 1153030369411907652) (lf 16040960235) (lf 16040960235)) (lf 3211559))) (node (node (node (lf 2483200005) (lf 3162487) (lf 2483200005) (lf 2483200005)) (node (lf 7717969971) (lf 9298113875234985246772) (lf 7717969971) (lf 7717969971)) (node (lf 14430134419) (lf 1153003977374351372) (lf 14430134419) (lf 14430134419)) (lf 141303419314385)) (node (node (lf 13758472331) (lf 963877534855512118) (lf 13758472331) (lf 13758472331)) (node (lf 16711622837) (lf 1130494775062216712) (lf 16711622837) (lf 16711622837)) (node (lf 2056395) (lf 1153022669743390742) (lf 2056395) (lf 2056395)) (lf 140204310421719)) (node (node (lf 1810573) (lf 11677466670) (lf 1810573) (lf 1810573)) (node (lf 97926681115941660810297348) (lf 137999715860516) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 1153035864956862502) (lf 1892455) (lf 1892455)) (lf 1157564759124410608)) (node (node (lf 1044936280432230536) (lf 138552827412566) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 15772246155) (lf 1130537660848177232) (lf 15772246155) (lf 15772246155)) (node (lf 139104127639757) (lf 1153035867104346182) (lf 139104127639757) (lf 139104127639757)) (lf 3178809))) (node (node (node (lf 4764803079) (lf 3383707) (lf 4764803079) (lf 4764803079)) (node (lf 134702591025331) (lf 1117010367546572854) (lf 134702591025331) (lf 134702591025331)) (node (lf 117112149942421) (lf 792723703900438542) (lf 117112149942421) (lf 117112149942421)) (lf 16309182643)) (node (node (lf 10109185075051545919507) (lf 1144024269602144328) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 4362575925) (lf 1130504670935449612) (lf 4362575925) (lf 4362575925)) (node (lf 17047478486) (lf 1153012775078117412) (lf 17047478486) (lf 17047478486)) (lf 136905775456441)) (node (node (lf 10773132750418740527108) (lf 12080382004) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 127008023060679) (lf 1130537658029604902) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911015) (lf 1044943977013116998) (lf 16040911015) (lf 16040911015)) (lf 3416479)) (node (node (lf 11068532857727317475340) (lf 7379508371979579588652) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 112713566560397) (lf 1130538762373087342) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007368015970476) (lf 1108015258624950360) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3260741))) (node (node (node (lf 7305658333200028598407) (lf 13690830915) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339772796967) (lf 136355548889152) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426780905495) (lf 6789140490831622602772) (lf 65426780905495) (lf 65426780905495)) (lf 136905641205973)) (node (node (lf 14295408773) (lf 136353803845699) (lf 14295408773) (lf 14295408773)) (node (lf 8523358271) (lf 1130493676355878932) (lf 8523358271) (lf 8523358271)) (node (lf 1925349) (lf 7674737337554715590692) (lf 1925349) (lf 1925349)) (lf 2056435)) (node (node (lf 10847144907794593103878) (lf 13690830912) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333745223) (lf 1130517868027969592) (lf 57730333745223) (lf 57730333745223)) (node (lf 16712016103) (lf 1153029269094957112) (lf 16712016103) (lf 16712016103)) (lf 3162391)) (node (node (lf 8707709974640019669132) (lf 1144050656337707052) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436399631) (lf 7305658325498614562824) (lf 5436399631) (lf 5436399631)) (lf 132507192058031) (lf 3211609)))) (node (node (node (node (lf 1597575) (lf 3211625) (lf 1597575) (lf 1597575)) (node (lf 8781505959783715651750) (lf 1116992775226048564) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027423944) (lf 1044909887320686600) (lf 14027423944) (lf 14027423944)) (lf 132507192107185)) (node (node (lf 11476770955) (lf 819750800632234030) (lf 11476770955) (lf 11476770955)) (node (lf 1515577) (lf 1135043459230433356) (lf 1515577) (lf 1515577)) (node (lf 1549291054346960968) (lf 6789140491931134230550) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 13798732086116386390102)) (node (node (lf 1237141) (lf 11543248940) (lf 1237141) (lf 1237141)) (node (lf 614467) (lf 1130531059885998102) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 9076861023945032040484) (lf 7852564517) (lf 7852564517)) (lf 141304358953151)) (node (node (lf 11879620745) (lf 16644669516) (lf 11879620745) (lf 11879620745)) (node (lf 128106595131529) (lf 1130517868967493702) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 9002947964452679057476) (lf 16040943787) (lf 16040943787)) (lf 3244331))) (node (node (node (lf 13221568645) (lf 3342711) (lf 13221568645) (lf 13221568645)) (node (lf 12282388627) (lf 1135007169977516086) (lf 12282388627) (lf 12282388627)) (node (lf 64327403610195) (lf 1153011673955860492) (lf 64327403610195) (lf 64327403610195)) (lf 9445818464107210014896)) (node (node (lf 918828891447050372) (lf 112155286855744) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11585104751533025017898) (lf 1130512367248523272) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 6510321741) (lf 1153030366324899862) (lf 6510321741) (lf 6510321741)) (lf 140204310192311)) (node (node (lf 19193643022) (lf 117659421818926) (lf 19193643022) (lf 19193643022)) (node (lf 112713432342661) (lf 1130537657895387172) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274535) (lf 882806693846089784) (lf 7047274535) (lf 7047274535)) (lf 141304291852528)) (node (node (lf 7181017131) (lf 16912449632) (lf 7181017131) (lf 7181017131)) (node (lf 42336231399437) (lf 138004682096728) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057823949) (lf 140750776631366) (lf 132507057823949) (lf 132507057823949)) (lf 3359035))) (node (node (node (lf 4764917767) (lf 3506559) (lf 4764917767) (lf 4764917767)) (node (lf 101716973625493) (lf 1144050657008795702) (lf 101716973625493) (lf 101716973625493)) (node (lf 990909030104334484) (lf 7674584203072756809742) (lf 990909030104334484) (lf 990909030104334484)) (lf 68727329169461)) (node (node (lf 1220629) (lf 112163273048140) (lf 1220629) (lf 1220629)) (node (lf 8389107765) (lf 140754333827084) (lf 8389107765) (lf 8389107765)) (node (lf 193520556802136) (lf 140749300858916) (lf 193520556802136) (lf 193520556802136)) (lf 141303956185273)) (node (node (lf 12148121765) (lf 139650057355316) (lf 12148121765) (lf 12148121765)) (node (lf 963880284776317062) (lf 138001864065092) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9076870068535266164902) (lf 127555160834136) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211529)) (node (node (lf 95119232770189) (lf 9297978762848117375020) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 140754334695542) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826572574823) (lf 9076897092324469669996) (lf 69826572574823) (lf 69826572574823)) (lf 3211591))) (node (node (node (lf 1188989884648439812) (lf 786499) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 65424767508503) (lf 1144052852273938496) (lf 65424767508503) (lf 65424767508503)) (node (lf 122609976533143) (lf 96766956077076) (lf 122609976533143) (lf 122609976533143)) (lf 139104664461493)) (node (node (lf 14295670933) (lf 1144031966183538774) (lf 14295670933) (lf 14295670933)) (node (lf 516143) (lf 1130511268542185492) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 8781541981979301953572) (lf 1990887) (lf 1990887)) (lf 14020088513050675347516)) (node (node (lf 15503581351) (lf 16107044928) (lf 15503581351) (lf 15503581351)) (node (lf 57729796874309) (lf 1130534360702631992) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835899593) (lf 140749837107256) (lf 136904835899593) (lf 136904835899593)) (lf 3408159)) (node (node (lf 61026049810447) (lf 7896026214343152943150) (lf 61026049810447) (lf 61026049810447)) (node (lf 7449665551) (lf 1153022668803866632) (lf 7449665551) (lf 7449665551)) (lf 1144046262788374758) (lf 3391835))))) (node (node (node (node (node (lf 155655) (lf 3408225) (lf 155655) (lf 155655)) (node (lf 97318524510375) (lf 1135002771931004974) (lf 97318524510375) (lf 97318524510375)) (node (lf 1712209) (lf 1153029265873731592) (lf 1712209) (lf 1712209)) (lf 1144045712696983726)) (node (node (lf 13490004103) (lf 2031651) (lf 13490004103) (lf 13490004103)) (node (lf 135802102669479) (lf 9371909869724328706120) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553951382) (lf 7674728321559367811092) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9298276040563618382004)) (node (node (lf 3691175943) (lf 139651063988320) (lf 3691175943) (lf 3691175943)) (node (lf 17114325167) (lf 1130534358286712852) (lf 17114325167) (lf 17114325167)) (node (lf 1990851) (lf 8707800041680603316260) (lf 1990851) (lf 1990851)) (lf 141304224522429)) (node (node (lf 8486322024707295297670) (lf 116561655005256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333810761) (lf 891820486613844036) (lf 57730333810761) (lf 57730333810761)) (node (lf 16175145161) (lf 7674737355146901635140) (lf 16175145161) (lf 16175145161)) (lf 3178789))) (node (node (node (lf 872488965) (lf 3375473) (lf 872488965) (lf 872488965)) (node (lf 11879702701) (lf 1117002670830846004) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 140746615881736) (lf 1728595) (lf 1728595)) (lf 141303419363505)) (node (node (lf 1155085) (lf 107214464090164) (lf 1155085) (lf 1155085)) (node (lf 12416639157) (lf 9372081013107238862932) (lf 12416639157) (lf 12416639157)) (node (lf 1810635) (lf 9076536757075279380502) (lf 1810635) (lf 1810635)) (lf 136905775538359)) (node (node (lf 12416376969) (lf 11543511084) (lf 12416376969) (lf 12416376969)) (node (lf 1728707) (lf 140754333909014) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 1153022670817132582) (lf 15638241445) (lf 15638241445)) (lf 9445881521099733975230)) (node (node (lf 12416589961) (lf 131955623329876) (lf 12416589961) (lf 12416589961)) (node (lf 1044949476249731208) (lf 1130537660177088582) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68727060930605) (lf 1107993268392230980) (lf 68727060930605) (lf 68727060930605)) (lf 3408175))) (node (node (node (lf 13221666949) (lf 3391869) (lf 13221666949) (lf 13221666949)) (node (lf 64324987412517) (lf 9371846809433940754486) (lf 64324987412517) (lf 64324987412517)) (node (lf 48933972254741) (lf 1153030365653811212) (lf 48933972254741) (lf 48933972254741)) (lf 7986913395)) (node (node (lf 95667109314694) (lf 918844280247222307) (lf 95667109314694) (lf 95667109314694)) (node (lf 1564851) (lf 1130533257969762312) (lf 1564851) (lf 1564851)) (node (lf 14832804045) (lf 6789149506826970382372) (lf 14832804045) (lf 14832804045)) (lf 9372063017957162926262)) (node (node (lf 1351843) (lf 139649654702126) (lf 1351843) (lf 1351843)) (node (lf 8412634141899923931268) (lf 1130511269750145062) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6912794663) (lf 891820490170613828) (lf 6912794663) (lf 6912794663)) (lf 3219847)) (node (node (lf 11745452171) (lf 16913465468) (lf 11745452171) (lf 11745452171)) (node (lf 100344237589254090412032012) (lf 1130534363923857512) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127590605) (lf 1044949469739286608) (lf 139104127590605) (lf 139104127590605)) (lf 3408193))) (node (node (node (lf 13355786375) (lf 12215148598) (lf 13355786375) (lf 13355786375)) (node (lf 6936804533563976614036) (lf 1135019264605519936) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 1153022669206519822) (lf 1761367) (lf 1761367)) (lf 136905641320629)) (node (node (lf 14295408787) (lf 1080980471888609364) (lf 14295408787) (lf 14295408787)) (node (lf 1548461) (lf 1130494775464869902) (lf 1548461) (lf 1548461)) (node (lf 827459) (lf 9076626836764408348708) (lf 827459) (lf 827459)) (lf 1153058410180968632)) (node (node (lf 99517413499013) (lf 117659958689846) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453701) (lf 138004548419692) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621353597059760200) (lf 1108015262517346412) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3195149)) (node (node (lf 130304007577741) (lf 1117009267363840044) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132676) (lf 6124994647185017716744) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 69826438324271) (lf 3457357)))) (node (node (node (node (lf 1106053) (lf 3539297) (lf 1106053) (lf 1106053)) (node (lf 131404458762415) (lf 8855337970971087274030) (lf 131404458762415) (lf 131404458762415)) (node (lf 7583965257) (lf 8707754990291166740488) (lf 7583965257) (lf 7583965257)) (lf 62129856913489)) (node (node (lf 1646729) (lf 16912449571) (lf 1646729) (lf 1646729)) (node (lf 135801968320663) (lf 1144050658216755272) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348821) (lf 1153030366190682132) (lf 53332287348821) (lf 53332287348821)) (lf 2023543)) (node (node (lf 12282159251) (lf 138555109113923) (lf 12282159251) (lf 12282159251)) (node (lf 1441187619047702584) (lf 1130493676490096662) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852597349) (lf 1153035864822644772) (lf 7852597349) (lf 7852597349)) (lf 9445872513899808129212)) (node (node (lf 12416589991) (lf 16644636744) (lf 12416589991) (lf 12416589991)) (node (lf 114912455614661) (lf 138001863344196) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449976939) (lf 8781541999571487998020) (lf 7449976939) (lf 7449976939)) (lf 3309861))) (node (node (node (lf 1409392645) (lf 3424627) (lf 1409392645) (lf 1409392645)) (node (lf 131953275027628) (lf 9298077846437966217268) (lf 131953275027628) (lf 131953275027628)) (node (lf 16309199059) (lf 1153055654153191432) (lf 16309199059) (lf 16309199059)) (lf 141303419347153)) (node (node (lf 1207006484530044938) (lf 900819991971561526) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 16711622839) (lf 1130484879457419272) (lf 16711622839) (lf 16711622839)) (node (lf 2056415) (lf 96767090294806) (lf 2056415) (lf 2056415)) (lf 136905775440087)) (node (node (lf 1515657) (lf 139649520484396) (lf 1515657) (lf 1515657)) (node (lf 46734412128261) (lf 1130511269615927332) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443547845) (lf 891803991590617126) (lf 16443547845) (lf 16443547845)) (lf 141304359002353)) (node (node (lf 828759099600830600) (lf 14362083414) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5167996939) (lf 1130531063778312272) (lf 5167996939) (lf 5167996939)) (node (lf 139104396091627) (lf 1153055658179723332) (lf 139104396091627) (lf 139104396091627)) (lf 3391797))) (node (node (node (lf 1006706695) (lf 3506557) (lf 1006706695) (lf 1006706695)) (node (lf 64324987297813) (lf 1117009268034928694) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632900) (lf 6051198666989325418510) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16443662515)) (node (node (lf 11678113926) (lf 963880284506996808) (lf 11678113926) (lf 11678113926)) (node (lf 2056371) (lf 140754333794312) (lf 2056371) (lf 2056371)) (node (lf 1810637) (lf 747687704002871332) (lf 1810637) (lf 1810637)) (lf 136905775554745)) (node (node (lf 1351717) (lf 112162266251316) (lf 1351717) (lf 1351717)) (node (lf 5839069255) (lf 1130531060959739942) (lf 5839069255) (lf 5839069255)) (node (lf 15638257831) (lf 140750643134532) (lf 15638257831) (lf 15638257831)) (lf 3318163)) (node (node (lf 59926403915789) (lf 7379481350381815316524) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082885) (lf 1130534364192292972) (lf 114912724082885) (lf 114912724082885)) (node (lf 9298240007368016167116) (lf 9076861048134287851600) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3547567))) (node (node (node (lf 11208417415) (lf 13422362659) (lf 11208417415) (lf 11208417415)) (node (lf 9002857884217955877012) (lf 1135023662652096576) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254295) (lf 9076861011850404134926) (lf 65426915254295) (lf 65426915254295)) (lf 139104933028069)) (node (node (lf 1482901) (lf 1144030866671910996) (lf 1482901) (lf 1482901)) (node (lf 4362592311) (lf 1130531059349127182) (lf 4362592311) (lf 4362592311)) (node (lf 843811) (lf 882795692824231972) (lf 843811) (lf 843811)) (lf 1007731)) (node (node (lf 1368103) (lf 138550679928886) (lf 1368103) (lf 1368103)) (node (lf 48933703852103) (lf 17181925552) (lf 48933703852103) (lf 48933703852103)) (node (lf 132506789404873) (lf 140753998577782) (lf 132506789404873) (lf 132506789404873)) (lf 3195157)) (node (node (lf 6936768500368374268044) (lf 9371909854331165917228) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854107422429315212) (lf 7305649318299359805448) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 140203907735787) (lf 3539279)))) (node (node (node (node (lf 1138823) (lf 3309923) (lf 1138823) (lf 1138823)) (node (lf 105015105872015) (lf 9372080992216517935150) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192781) (lf 936823495189987336) (lf 62128917192781) (lf 62128917192781)) (lf 132507192107241)) (node (node (lf 2885804043) (lf 17046683715) (lf 2885804043) (lf 2885804043)) (node (lf 9076626847213796245654) (lf 9371900864724097204300) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691792317210438565960) (lf 9076861015148939018260) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 69826975162455)) (node (node (lf 14429905047) (lf 95669054717996) (lf 14429905047) (lf 14429905047)) (node (lf 1597507) (lf 1130511268676403222) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 1107975676206186532) (lf 7315693637) (lf 7315693637)) (lf 1720444884832075838)) (node (node (lf 15637880999) (lf 117661435084876) (lf 15637880999) (lf 15637880999)) (node (lf 128106595147913) (lf 1130537660042870852) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726091) (lf 936856480538820676) (lf 15906726091) (lf 15906726091)) (lf 3260711))) (node (node (node (lf 4630683653) (lf 3211639) (lf 4630683653) (lf 4630683653)) (node (lf 12282405043) (lf 1117024661063729204) (lf 12282405043) (lf 12282405043)) (node (lf 16309182611) (lf 7305649320498383061004) (lf 16309182611) (lf 16309182611)) (lf 141303419314353)) (node (node (lf 11610988677) (lf 107214598307894) (lf 11610988677) (lf 11610988677)) (node (lf 2039993) (lf 138000521560072) (lf 2039993) (lf 2039993)) (node (lf 1126021967398977738) (lf 7305793441184017317910) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 140204310421687)) (node (node (lf 120958896734348) (lf 109962840309806) (lf 120958896734348) (lf 120958896734348)) (node (lf 97926681115943859833552900) (lf 1130531060825522212) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449944167) (lf 140748629147686) (lf 7449944167) (lf 7449944167)) (lf 1157564759124410608)) (node (node (lf 1044936280432214152) (lf 139652339056726) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1053954476615417994) (lf 140754334384208) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127639725) (lf 1044943972181147718) (lf 139104127639725) (lf 139104127639725)) (lf 3211577))) (node (node (node (lf 1543626759) (lf 3408255) (lf 1543626759) (lf 1543626759)) (node (lf 99517816152213) (lf 9371909859828724056118) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510330671253) (lf 6789140487533087719438) (lf 121510330671253) (lf 121510330671253)) (lf 9224480056519836713138)) (node (node (lf 10134659219) (lf 954875276826345539) (lf 10134659219) (lf 10134659219)) (node (lf 4362575917) (lf 1130531059214909452) (lf 4362575917) (lf 4362575917)) (node (lf 53332555800657) (lf 891809494249029668) (lf 53332555800657) (lf 53332555800657)) (lf 141303956283625)) (node (node (lf 10773348927599370608674) (lf 131953475846196) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 118210990497927) (lf 1130538757541249062) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781959) (lf 140750777352262) (lf 16577781959) (lf 16577781959)) (lf 3482023)) (node (node (lf 11068532865973856059404) (lf 819749694476828716) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130305886871693) (lf 140754334629998) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298226494919463764140) (lf 140753863868504) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3293509))) (node (node (node (lf 1122313) (lf 14227767363) (lf 1122313) (lf 1122313)) (node (lf 34638441930775) (lf 1144046255204073536) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804116164807) (lf 7305649324896429572116) (lf 135804116164807) (lf 135804116164807)) (lf 136905641205941)) (node (node (lf 14295670933) (lf 136353804738646) (lf 14295670933) (lf 14295670933)) (node (lf 4228309039) (lf 1130494775867523092) (lf 4228309039) (lf 4228309039)) (node (lf 1990885) (lf 891802892078989348) (lf 1990885) (lf 1990885)) (lf 2056427)) (node (node (lf 10847144912192639614982) (lf 14227767360) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933166964745) (lf 138001058037816) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257865) (lf 891813887195267128) (lf 15638257865) (lf 15638257865)) (lf 3277079)) (node (node (lf 1433647) (lf 819750793988456494) (lf 1433647) (lf 1433647)) (node (lf 7449747471) (lf 1153012773199069192) (lf 7449747471) (lf 7449747471)) (lf 140203907735727) (lf 3277145)))) (node (node (node (node (lf 1204363) (lf 3260777) (lf 1204363) (lf 1204363)) (node (lf 8781442908838841073806) (lf 9297978767246163886132) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131955422757064) (lf 1062924286098604040) (lf 131955422757064) (lf 131955422757064)) (lf 141303419363561)) (node (node (lf 13624254603) (lf 1135002771931029550) (lf 13624254603) (lf 13624254603)) (node (lf 35737953558581) (lf 9372081008709192351820) (lf 35737953558581) (lf 35737953558581)) (node (lf 761931) (lf 7231862349700968775702) (lf 761931) (lf 761931)) (lf 13798732086116386390070)) (node (node (lf 10134659209) (lf 109962706092076) (lf 10134659209) (lf 10134659209)) (node (lf 680003) (lf 1130533258909286422) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 828759099599945766) (lf 6778560549) (lf 6778560549)) (lf 141304358887615)) (node (node (lf 15637815461) (lf 138552156323916) (lf 15637815461) (lf 15637815461)) (node (lf 1044949476249747652) (lf 138001997561926) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9224444023324234301610) (lf 1153035866970128452) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375405))) (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (node (lf 16308953267) (lf 1144014369366474806) (lf 16308953267) (lf 16308953267)) (node (lf 48933972369429) (lf 1153012773467504652) (lf 48933972369429) (lf 48933972369429)) (lf 8892402629997261095088)) (node (node (lf 1171471) (lf 116561319460928) (lf 1171471) (lf 1171471)) (node (lf 1564861) (lf 1130517864806744072) (lf 1564861) (lf 1564861)) (node (lf 8389402717) (lf 936831191771381782) (lf 8389402717) (lf 8389402717)) (lf 9372063017957968363734)) (node (node (lf 157234323701774) (lf 11677728814) (lf 157234323701774) (lf 157234323701774)) (node (lf 125908377247941) (lf 1130538757407031332) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986864231) (lf 101166881636408) (lf 7986864231) (lf 7986864231)) (lf 141304157634800)) (node (node (lf 90068884478223274941366282) (lf 17046683744) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928820162629) (lf 138005084799064) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057823917) (lf 1153049061244076102) (lf 132507057823917) (lf 132507057823917)) (lf 3391803))) (node (node (node (lf 4765048839) (lf 3539327) (lf 4765048839) (lf 4765048839)) (node (lf 134702591025317) (lf 136352864206912) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269653364884) (lf 738668410120208398) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 13724936101522781798452)) (node (node (lf 1243022085866012676) (lf 1144026463994478659) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 8389107757) (lf 1130484879860072462) (lf 8389107757) (lf 8389107757)) (node (lf 193520556802128) (lf 7231952429390097743908) (lf 193520556802128) (lf 193520556802128)) (lf 1153058410315284712)) (node (node (lf 11611185285) (lf 12214337590) (lf 11611185285) (lf 11611185285)) (node (lf 1035937878814244998) (lf 138001998282822) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1908841) (lf 129754184122456) (lf 1908841) (lf 1908841)) (lf 3227913)) (node (node (lf 130303739125925) (lf 954857684640202796) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323533) (lf 630578720528236552) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523751535) (lf 1153056760375722092) (lf 8523751535) (lf 8523751535)) (lf 3260743))) (node (node (node (lf 1188989884648439812) (lf 1597536) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 65424633258007) (lf 7896125307828606435400) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804653068439) (lf 140749300727828) (lf 135804653068439) (lf 135804653068439)) (lf 139104664330421)) (node (node (lf 117110136283269) (lf 131952334995552) (lf 117110136283269) (lf 117110136283269)) (node (lf 8523341871) (lf 1130512368053829652) (lf 8523341871) (lf 8523341871)) (node (lf 1892547) (lf 9076689887159191650340) (lf 1892547) (lf 1892547)) (lf 14020088513050675216444)) (node (node (lf 12282290311) (lf 2031680) (lf 12282290311) (lf 12282290311)) (node (lf 44535120437257) (lf 1130537659237564472) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712016101) (lf 9076861034940148318264) (lf 16712016101) (lf 16712016101)) (lf 3440927)) (node (node (lf 61027123585063) (lf 8855256906177794457646) (lf 61027123585063) (lf 61027123585063)) (node (lf 1504262754050588742) (lf 7305793433487435923464) (lf 1504262754050588742) (lf 1504262754050588742)) (lf 9372026984762366017710) (lf 3440987))))) (node (node (node (node (node (lf 155659) (lf 3473761) (lf 155659) (lf 155659)) (node (lf 105015240155303) (lf 1144009971319963694) (lf 105015240155303) (lf 105015240155303)) (node (lf 6510223437) (lf 7674737322161552801800) (lf 6510223437) (lf 6510223437)) (lf 1974385)) (node (node (lf 13490004103) (lf 2031779) (lf 13490004103) (lf 13490004103)) (node (lf 135802102669463) (lf 1117024662405906504) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108003719927611542) (lf 882786896731209748) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 9150688575524852891828)) (node (node (lf 5838659591) (lf 136355548889155) (lf 5838659591) (lf 5838659591)) (node (lf 139650796011694) (lf 1130537656821645332) (lf 139650796011694) (lf 139650796011694)) (node (lf 8929278100447367282850) (lf 8781587017975575740452) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 9445872513900345131228)) (node (node (lf 11879637157) (lf 117661166649416) (lf 11879637157) (lf 11879637157)) (node (lf 48933703852041) (lf 1130512371275055172) (lf 48933703852041) (lf 48933703852041)) (node (lf 16712016073) (lf 891820484265033796) (lf 16712016073) (lf 16712016073)) (lf 3195173))) (node (node (node (lf 1409359877) (lf 3408241) (lf 1409359877) (lf 1409359877)) (node (lf 132503030849709) (lf 9298059832039456702516) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839167571) (lf 1153049057083326472) (lf 5839167571) (lf 5839167571)) (lf 132507191877809)) (node (node (lf 1206988890263601156) (lf 1080971125033140276) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 136901614297269) (lf 1144050659156279382) (lf 136901614297269) (lf 136901614297269)) (node (lf 2056413) (lf 792724803948953622) (lf 2056413) (lf 2056413)) (lf 140204444672231)) (node (node (lf 1220745) (lf 131952938975276) (lf 1220745) (lf 1220745)) (node (lf 1613893) (lf 1130494776941264932) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 7305793449980110340134) (lf 16443613413) (lf 16443613413)) (lf 9445881521099197104318)) (node (node (lf 15637881009) (lf 16644735060) (lf 15637881009) (lf 15637881009)) (node (lf 1663051) (lf 1130538759688732742) (lf 1663051) (lf 1663051)) (node (lf 62129722466349) (lf 140750642413636) (lf 62129722466349) (lf 62129722466349)) (lf 3457327))) (node (node (node (lf 13221798021) (lf 3416479) (lf 13221798021) (lf 13221798021)) (node (lf 31339638464533) (lf 7822338321638029361206) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610133) (lf 140746884317196) (lf 64327403610133) (lf 64327403610133)) (lf 111830139851395719213236274)) (node (node (lf 9597698182) (lf 954873077803057187) (lf 9597698182) (lf 9597698182)) (node (lf 1564843) (lf 1130534357481406472) (lf 1564843) (lf 1564843)) (node (lf 16980353237) (lf 7231871364596804927524) (lf 16980353237) (lf 16980353237)) (lf 9372058511608756486326)) (node (node (lf 1368227) (lf 100067638165556) (lf 1368227) (lf 1368227)) (node (lf 8412670170696942895236) (lf 1130512369261789222) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040927463) (lf 936856486444400708) (lf 16040927463) (lf 16040927463)) (lf 3260675)) (node (node (lf 15772016811) (lf 17047683198) (lf 15772016811) (lf 15772016811)) (node (lf 100344827885064449117683724) (lf 1130537662458789992) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127590573) (lf 1107999865461997648) (lf 139104127590573) (lf 139104127590573)) (lf 3473729))) (node (node (node (lf 10134610055) (lf 524323) (lf 10134610055) (lf 10134610055)) (node (lf 9002857885867424759972) (lf 1144026463994478656) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106587159) (lf 882783598196326414) (lf 48934106587159) (lf 48934106587159)) (lf 139104664576213)) (node (node (lf 12147925139) (lf 136353669611587) (lf 12147925139) (lf 12147925139)) (node (lf 16980091053) (lf 138000521609230) (lf 16980091053) (lf 16980091053)) (node (lf 827427) (lf 1153022670682914852) (lf 827427) (lf 827427)) (lf 2056315)) (node (node (lf 125906229502117) (lf 12214599734) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964805) (lf 138004682637422) (lf 48933166964805) (lf 48933166964805)) (node (lf 1621357445551800392) (lf 140753327489132) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 3244301)) (node (node (lf 130304812884133) (lf 9298113870836938735660) (lf 130304812884133) (lf 130304812884133)) (node (lf 8117504253868195217548) (lf 7305586267904576503816) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7449960495) (lf 3490125)))) (node (node (node (node (lf 1138821) (lf 3162467) (lf 1138821) (lf 1138821)) (node (lf 131403519221903) (lf 7822338317239982850094) (lf 131403519221903) (lf 131403519221903)) (node (lf 7584096337) (lf 9002902895471056437256) (lf 7584096337) (lf 7584096337)) (lf 62129722695761)) (node (node (lf 1138699) (lf 16912769148) (lf 1138699) (lf 1138699)) (node (lf 7010591510958326464662) (lf 8855392030659290234956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106603593) (lf 9002947938064399990804) (lf 48934106603593) (lf 48934106603593)) (lf 69826975260759)) (node (node (lf 14429642899) (lf 139654620758083) (lf 14429642899) (lf 14429642899)) (node (lf 175926223028284) (lf 1130494776001740822) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047258181) (lf 1044925280483475492) (lf 7047258181) (lf 7047258181)) (lf 9335178535360133824700)) (node (node (lf 11879637129) (lf 138551887888456) (lf 11879637129) (lf 11879637129)) (node (lf 128106595147973) (lf 1130531062973005892) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742795) (lf 9002902928456405270596) (lf 7315742795) (lf 7315742795)) (lf 3326245))) (node (node (node (lf 2483134469) (lf 3195253) (lf 2483134469) (lf 2483134469)) (node (lf 1466419) (lf 8855392017465150701620) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 6051171644292049518604) (lf 14295916691) (lf 14295916691)) (lf 141303419347121)) (node (node (lf 9887797121270128132100) (lf 900827140072210486) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1515701) (lf 1130485978969063432) (lf 1515701) (lf 1515701)) (node (lf 1728715) (lf 1107982275423682582) (lf 1728715) (lf 1728715)) (lf 136905775440055)) (node (node (lf 101165137297544) (lf 98967723868206) (lf 101165137297544) (lf 101165137297544)) (node (lf 97926090784102505085681668) (lf 1130512369127571492) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443547813) (lf 1153030367398641702) (lf 16443547813) (lf 16443547813)) (lf 141304358969585)) (node (node (lf 1044936280432230564) (lf 131955757547606) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 15772262603) (lf 1130533262801600592) (lf 15772262603) (lf 15772262603)) (node (lf 132507057873101) (lf 936857580050448454) (lf 132507057873101) (lf 132507057873101)) (lf 3424565))) (node (node (node (lf 1543577607) (lf 3539325) (lf 1543577607) (lf 1543577607)) (node (lf 93091568025198314593337380) (lf 9298113876334496874550) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762089264516544363790356) (lf 6051207674188580175886) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16577880275)) (node (node (lf 1204243) (lf 1080973872671359048) (lf 1204243) (lf 1204243)) (node (lf 2056363) (lf 1130484879725854732) (lf 2056363) (lf 2056363)) (node (lf 2072797) (lf 8560036937906308562980) (lf 2072797) (lf 2072797)) (lf 141303956300009)) (node (node (lf 29140078338053) (lf 116560312827956) (lf 29140078338053) (lf 29140078338053)) (node (lf 6912811079) (lf 1130533259983028262) (lf 6912811079) (lf 6912811079)) (node (lf 16577847527) (lf 936857585956028486) (lf 16577847527) (lf 16577847527)) (lf 3326211)) (node (node (lf 11068316684945203691532) (lf 7527055302971760164908) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912724082829) (lf 1130537662727225452) (lf 114912724082829) (lf 114912724082829)) (node (lf 9298240007368016167084) (lf 1153055658985029712) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3178821))) (node (node (node (lf 13355901063) (lf 13422362691) (lf 13355901063) (lf 13355901063)) (node (lf 9002857885867424645268) (lf 1144030862041055296) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426781003847) (lf 1153052356020912142) (lf 65426781003847) (lf 65426781003847)) (lf 139104933028053)) (node (node (lf 1745045) (lf 117660831187030) (lf 1745045) (lf 1745045)) (node (lf 4362592303) (lf 140754333843470) (lf 4362592303) (lf 4362592303)) (node (lf 106994141370981130044981282) (lf 8560172045895129923620) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2072827)) (node (node (lf 10846928735012479320070) (lf 139650191573046) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874311) (lf 1130511270958104632) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175145191) (lf 7305793459875714990136) (lf 16175145191) (lf 16175145191)) (lf 3277077)) (node (node (lf 8707709976289488486564) (lf 9298239971626505338924) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898083468) (lf 7674584199774221926408) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 132507192090799) (lf 3391829)))) (node (node (node (node (lf 1204359) (lf 3342691) (lf 1204359) (lf 1204359)) (node (lf 131403384938639) (lf 7379517383576880857140) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192777) (lf 8560226073697495678984) (lf 62128917192777) (lf 62128917192777)) (lf 141303419363565)) (node (node (lf 5033287691) (lf 783720904101576748) (lf 5033287691) (lf 5033287691)) (node (lf 9076653869361651826838) (lf 1117010369022967884) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1549287205854937160) (lf 1153055654958497812) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 69826975162423)) (node (node (lf 118209782145171) (lf 98967589650476) (lf 118209782145171) (lf 118209782145171)) (node (lf 565315) (lf 1130512368188047382) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 140748494929956) (lf 7315693605) (lf 7315693605)) (lf 14093884496544902529086)) (node (node (lf 15637733513) (lf 13690994764) (lf 15637733513) (lf 15637733513)) (node (lf 128107132035269) (lf 1130538759554515012) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726059) (lf 8560226106682844512324) (lf 15906726059) (lf 15906726059)) (lf 3309863))) (node (node (node (lf 4630814725) (lf 3252619) (lf 4630814725) (lf 4630814725)) (node (lf 12148170899) (lf 9298239976024551850036) (lf 12148170899) (lf 12148170899)) (node (lf 8929188018558074372242) (lf 7674584201973245181964) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 141303419117745)) (node (node (lf 13758472325) (lf 1080971125167358006) (lf 13758472325) (lf 13758472325)) (node (lf 516157) (lf 1130504670667014152) (lf 516157) (lf 516157)) (node (lf 1810525) (lf 1153029266813255702) (lf 1810525) (lf 1810525)) (lf 140204310323415)) (node (node (lf 19193315342) (lf 112161863598126) (lf 19193315342) (lf 19193315342)) (node (lf 117111747322053) (lf 1130533259848810532) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986815079) (lf 9076861025044543668262) (lf 7986815079) (lf 7986815079)) (lf 141304291885304)) (node (node (lf 3154485291) (lf 16107044960) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 138004279394392) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 1098987168514900038) (lf 130307900154029) (lf 130307900154029)) (lf 3277113))) (node (node (node (lf 2617368583) (lf 3441023) (lf 2617368583) (lf 2617368583)) (node (lf 134702322573477) (lf 9372026953419035902006) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704470204565) (lf 7231862345302922264590) (lf 134704470204565) (lf 134704470204565)) (lf 2007157)) (node (node (lf 12013707411) (lf 963882483530252364) (lf 12013707411) (lf 12013707411)) (node (lf 8389140541) (lf 1130533258238197772) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401323098192) (lf 936845490522816548) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 141303956283577)) (node (node (lf 10773348923200854310916) (lf 16644472884) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127008023044231) (lf 140754334040102) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577781927) (lf 114361021169744) (lf 16577781927) (lf 16577781927)) (lf 3547567)) (node (node (lf 90673421238057828838834188) (lf 7822239236948668891180) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510062301381) (lf 1130538762775740532) (lf 121510062301381) (lf 121510062301381)) (node (lf 9298240007367613317292) (lf 9076861061328427384936) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3342661))) (node (node (node (lf 145136138895364) (lf 14362001475) (lf 145136138895364) (lf 145136138895364)) (node (lf 31339772698647) (lf 138555109113920) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164759) (lf 7674584206371291693076) (lf 135804116164759) (lf 135804116164759)) (lf 136905641074869)) (node (node (lf 12147925125) (lf 1135024762163740739) (lf 12147925125) (lf 12147925125)) (node (lf 516151) (lf 138000521658388) (lf 516151) (lf 516151)) (node (lf 1876163) (lf 8560181053094384680996) (lf 1876163) (lf 1876163)) (lf 2072701)) (node (node (lf 12282355879) (lf 14362001472) (lf 12282355879) (lf 12282355879)) (node (lf 57729259986953) (lf 1130531062167699512) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803301) (lf 1153030368606601272) (lf 136905372803301) (lf 136905372803301)) (lf 3326231)) (node (node (lf 25841409253391) (lf 7379517380278345973806) (lf 25841409253391) (lf 25841409253391)) (node (lf 7449698375) (lf 140749300629512) (lf 7449698375) (lf 7449698375)) (lf 140203773485231) (lf 3342681)))) (node (node (node (node (lf 1597579) (lf 3309929) (lf 1597579) (lf 1597579)) (node (lf 8781505959783715651726) (lf 900818886352961588) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16107839692) (lf 1071931485487562760) (lf 16107839692) (lf 16107839692)) (lf 132507192074449)) (node (node (lf 11476787339) (lf 819754099167117364) (lf 11476787339) (lf 11476787339)) (node (lf 171527639580724) (lf 1117024663211212884) (lf 171527639580724) (lf 171527639580724)) (node (lf 1558312547454173258) (lf 7305649325995941199894) (lf 1558312547454173258) (lf 1558312547454173258)) (lf 13798700558169410289718)) (node (node (lf 12416376981) (lf 112161729380396) (lf 12416376981) (lf 12416376981)) (node (lf 1614019) (lf 1130534358420930582) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 96768164036646) (lf 15906709733) (lf 15906709733)) (lf 140204310388927)) (node (node (lf 12416491657) (lf 139651667968076) (lf 12416491657) (lf 12416491657)) (node (lf 936859236700815496) (lf 1130531063107223622) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1941613) (lf 1044942872669519940) (lf 1941613) (lf 1941613)) (lf 3391789))) (node (node (node (lf 11074117765) (lf 3187075) (lf 11074117765) (lf 11074117765)) (node (lf 16308920467) (lf 7896107283534492270646) (lf 16308920467) (lf 16308920467)) (node (lf 64327135158341) (lf 140749300662284) (lf 64327135158341) (lf 64327135158341)) (lf 9445818464106941382832)) (node (node (lf 3154239499) (lf 117660831105088) (lf 3154239499) (lf 3154239499)) (node (lf 1548467) (lf 74775045799944) (lf 1548467) (lf 1548467)) (node (lf 6241820749) (lf 1153035863883120662) (lf 6241820749) (lf 6241820749)) (lf 9372063017957968363702)) (node (node (lf 303139) (lf 131953073193006) (lf 303139) (lf 303139)) (node (lf 117111747289221) (lf 140754334023716) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927719) (lf 1098979475960266808) (lf 7449927719) (lf 7449927719)) (lf 3162371)) (node (node (lf 11745468587) (lf 16644964464) (lf 11745468587) (lf 11745468587)) (node (lf 44535388872717) (lf 138005219033176) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091597) (lf 9076861042636729712710) (lf 139104396091597) (lf 139104396091597)) (lf 3506491))) (node (node (node (lf 9597689991) (lf 117660831105059) (lf 9597689991) (lf 9597689991)) (node (lf 134702591025301) (lf 1144024264971190336) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098995421161226388) (lf 8560027918612425900046) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 13724904574675183108148)) (node (node (lf 10182981059645083369476) (lf 963886881576763476) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12685058221) (lf 1130485979371716622) (lf 12685058221) (lf 12685058221)) (node (lf 193520556769360) (lf 7305739405685070168100) (lf 193520556769360) (lf 193520556769360)) (lf 1153058410315284664)) (node (node (lf 15369347237) (lf 109963377180726) (lf 15369347237) (lf 15369347237)) (node (lf 8486466154191170060422) (lf 138002669371472) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282160193960349040712) (lf 134152230699096) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3260681)) (node (node (lf 130303739125901) (lf 963864884029161516) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306960629957) (lf 1152998479547695112) (lf 130306960629957) (lf 130306960629957)) (lf 69826572574767) (lf 3293511))) (node (node (node (lf 145140366778374) (lf 16107044899) (lf 145140366778374) (lf 145140366778374)) (node (lf 65424633159703) (lf 7896161336625625464904) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 828743701202665492) (lf 135804116066455) (lf 135804116066455)) (lf 134705544077493)) (node (node (lf 1237015) (lf 131954482479200) (lf 1237015) (lf 1237015)) (node (lf 1040447) (lf 1130517865612050452) (lf 1040447) (lf 1040447)) (node (lf 1892515) (lf 1153030367264423972) (lf 1892515) (lf 1892515)) (lf 14020088513050138345532)) (node (node (lf 15503646887) (lf 16912449600) (lf 15503646887) (lf 15503646887)) (node (lf 57730333745221) (lf 1130538758749208632) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241481) (lf 1153051259327840312) (lf 15638241481) (lf 15638241481)) (lf 3473695)) (node (node (lf 61026049777679) (lf 1116992774823395374) (lf 61026049777679) (lf 61026049777679)) (node (lf 1504246260973486094) (lf 7674728314962298044424) (lf 1504246260973486094) (lf 1504246260973486094)) (lf 1080995317913796782) (lf 3539291))))))
set_option maxRecDepth 524288 in
private def p27030 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14843624f399e72340a7a2c1410a8a05d27a1c847100a13627a0c14104ee3cee0ba8f3b0f213cfe18c81410a8a05d41a8827108ca1b0a75aceb506a13cf66798d0100a6342c75a8f369e7720fc3ac807e9e7333cc3b68e9d9996340402983190a8a01fc3b187c10fc20d440a0876110021e5c0b9817504e2119479b8d0b03ea032c62d83fb1a0e3a747914f378632150423483509e6b01140974f338d9e3432798c38b1a013c1e78387989e5f009c796c07d1e571d8c3e088210ac93ca629d82771dea3a8c7924f2790021e5a792c50b0ac93c8e2a786c70a021812790ce9710313c7e013811b18ed3c7638185cf1e3714043404f19862e146478bc44306653c561d1876d8322335a067c75b10821db408c811b019e31dc22380270496037a74ec7191a19122619083911d39121e24384a90911216603888589e2710ac2424f118c9214b42834f0f824e31da786c445066537ee18f8dfa9e17013c085800300f93c2613f8ef49e0f1f0441085609e0b00a40128c369e073b843ee4f018a8211cc1a84eff9dae014c77ec81f00fa3bee4008760852f1554032835e852b0a5416282969df30154048800a9d1f04fc7474ef78d0208e427a4ef582823baa779c14104f205d475185669de317fc302872f0e493bbe0a081731ddb3a9c03e4eeb8a7601640ba4ee98c921b343614ee786420d62772c14101a209dc0ba810b1dc71e54770c8230ee909be035835c81fb058407e826b84de0afc1354edf9bd204e276ec0ef0992117276dc4ef0d36204442088348d17129c25083030e491a1635587708baf0bc474244f58d1613d434245d38bae13cc2e94ed990961e8641587a09daf14e42b24ed58d923432769c53102d53b4622984b49d9f192429686829d9b0c7c298816b01ce03ec01080b306913b2e180828e9d9314a41f185d682af04fc01781cd02ad3b1e07d82689d8b02640624ec3813202ea760c6f10dde1cda362c6490d0d1b0636084fb0d893afe0a38ebd8aae061242bc8570f6320f43d84ebb8d7e1af414684829d7310b432a482f908220ba75bc099018d07060a481c100413ad6750807e9d6709e40ba4eb18032141a757c31900ba0d42756c78b1063208c4184eab846a0b42754c1470aa6141a753c6030eb13a9603d87878f0e21043ad4ea38c062062750c7d9107e1d6272bc0171cad3a7e1c4836f15752c1e5be8247160d209e37488269d3b00ec1a3464f8a0e1bcc32784b4908b01141a34753908a1d4c40284da9d370b5c37d46f9897a1be274cc31706613a5e41f87d89d2b04fc0ab46fb8dd21bea748c6f31d213a4e18b850f06f60cc2748c64b09693a3e123851100660562746c50f06fe1592745c29f0f2220fc3d94e898cfa1c2a743c3a909760f12742ce7909b53a0e37884d10d761c92740c2fb018604ea727c2ef1c9d39fe33c86670a0d39f616e85ab0dfd39ee26e8e79861e0f2e404880b0f910f1e1e3849d079539de25c849309ad39d637784c70cde1c3a386c4cb0e1939ce377870b0e1a192429385068e8b002c3a287429ce316641da4e6980de39a2737c6f10d421c9425486549cdb137438a8e6b9bce200a734c32108fe15541b04e67860a1ca2732c5230681398e28881568ee30c0c391474d8e9a1dc2730c6370841397e36b873a9cbb189c3004e5b841e032a108c439068d033610480cc813f027c10880c49cb31a7c27185649caf00740634e55847a0b42729c6770dc1394611a82909c9f0b5c1874de59c8a1ed23fac4ef1bca159a3a4c7490fea125a726c2d51bc51ca637887288f6f208c3db4e4b871e1d423f9ce490ac9001600280010fe53926722881a9c8f14c402383448fab20043ea47f381be1fcc24b4e4590821e1a721c465092d1e3e1c987518a9638ca103c7510f1d0816103820505a1390641187f49c7f02840634e3d896a0b0c09a4e3986420d6a719c32106b921661908e388eff007408c47799c661de21ffc3ff0eab1d543bf46f98dd21be23f5c8590fd538ee2c985fa9c7315641ae4e37837e089410f4e35899203bc09a47e98fd238ce429880281e7039407980209c6306fc10f4e2f898a116a716c32106c138ae70f84dc9c530c842ac83609c4f051c2ac81848ecf20dc3b34e2590a61fa23b7c8230edd1fce3f9876c9c471bbc3864e2190821f423aac7550fd51e7e423879e9c3f37c44024e1d8faa20043c646138b3e184a70dc58707491fce42087f29c33161c37147238de21c8a424c7d11082206a412c8250c211ebe3d7883d1091385e0df821a9c2b13c435f4e1389f614042fd48518a9e1afa412c85110a62092414c755105138466f388429c1f0b2c1114e0d8292052c1684e0b837e07c26f1c6eb0bba378a704c6ef05ce172c3874e079bfa0c2a702c15b05be07b23d6c8470f59380e2d281d49c0308d46ffc1bf05be0b426fecdf10f8937ee29683469bf31e14301c83f0f21180630084f90c05032e0658015019937de3e1830a901f21743e5c30b0eaf1d5c3e547ab8eae1eaa3a0c741101e13ba42cc82b10b11e9e101885910561e9a6fac3050e6937ce215845c904f184437f88271be3211c4224def8f8637b642987789bd704ec6f4c85b0f03202c3c04de790a621426f2c819107e203a6f1c2f30e2a3786187831390a2214c3e14311881e137215bc313056e0c426efc2f102712a6620784071531) (q (ReplayFast.packedGroup 6 0x3d7c78b4f718a960d627acc57d0a0d3c5e13b81410a9605d43c88795107e208c3ac877500fa3c2c015846519d60e3c1ac419599963384650827719ae3d042a1853f1a16341c310819519d600ac03e876110021e5c7ac8d0c832b152c78b406180fe340c030812d03293d9e0688445006a037a3b6c447092d0656681807f00c2048c0ca8ccb00c2012c6508bef19e6151418c8d0108d60d443ec883f0eb23aca0cac19500c333cc3b68063199615146708061194209dc18c804b1ecd3d6e2358f5a8edb33cc025876d00da019c6658bef18b6046c2a28c77004e030c7774f6b8a0217fa7adc3191eb51db66798ca119c20c640258d0108d61db46658f5b8a8a3d6c79fc2771e8901fe681807f17de3dac79f4f6f80b2150c7724f518e06343279fc07f17de340c0968cf31ea2338402d8f3e9ed70c842a5839506b920ce34986450d3e20cc3cc44638d620a5222fc45f0946118a7a3c05d1e8d3da625084809ecf340423583510fba208c3ba810b01a23c3a7b0c6b1090d3d7618f83469eb73c9c1a84f5789e617fa7aac4af0956120279fc319032e332c0a0854504ee3cfc0ba4f51824232827a7c035088a0344199810b0f9e1dce41f87728eff1dfc06244e789ce13847a6c27702e93c7618f80411e393d2e0fa80ca9e8f3cdc793869382821a4a74ece9d01953cfe3cc87c10fc20d442358d009e7b03440854f3b863209fc7808f451e4f3c9c3ef4f3980a201f23e8c7d110823cce3ad807c9e3b0f8c1a243e187c20f4c25a4f178a463d1a78ac47509693ace094807d004e31da74ec1f51ddd390e0fa80c8819f21043e88f1880ff340c03f80ce908b047c63b407f89ce138403f8e431a161db4665884500a209e479d4e439e6601fa275c6a10a0d0a2e0298f3680ff139c270828b1a161db4665805100fe1d84400879702ea09e42754df58c9a0b42145c4e11bea3404273876d1996014403f875b0ec2210440087d10f2e05d41388f631ea2338423f8f4119410a26144828b05a137d67218cf31bea142478a8e9c9beb341428a8ceb063e37d42a58f4c9beb33cc6fa8e438a923cf26fac0531a0a144c6848d0101021d8c3e087e11e6e342c32484e509c21d8c3b087c110021f843cb83511e7e11942358f39199520ce3e0883a8f73210440884ee866320fc419425f88ae097c34341df8006042a067cd030662033c0ef87b9108b3d5467047b983be340428f80810eb61d8c3b088410f8220043e887f70f2e1db4665814100a21ee468486cb0d26342a3dcc54b0f720e3c675831700563c5a3dcc32106be390c21c884483bf077c275cf6319c1077e2758d0b01021d84400879703be332c362c14100a21a4e2a18eb283bf3404040875b10821f442a5851f16621a4c1388e27032238cc7b0838f19d60c5c0158f190666342421c81df1a1907ae2c985d083bf3dac78e870303d6077c77b8df505a1020603f800101011a4e2a5851f0eb61d8442088010fa21ee414f82431ec21624349838f062e33aa349c54b0a3e16241c78ceb00563c641998d090872343438184f489d734042a583210d26332c028807f0eb61d8442088010fa21e5c3dc84eb19c23d2c7a744eb9eb601440a0854b0a3e0a7c0ba824309d614fc3628d0719d618547a3c38f0b111a4e7ab8d010d260004027808119421d6c23f828d10821f447a846939a02152c28f807f0eb61d8c42087c10fa21fdc3498f5108ca125c7b084390b120e3c675802b1e3234247b38d0c8d27340403f876110021ee43ad88410fa209c414f82431e8e33ac18b86c48b170c5c0158332819f0cc46818cf30632014c7ae8ccb0a8a162c79e86d30d9633846848f41194201fc3b187610f8220043f0879706a23d142328271019e3402321c5930bfd162e679854500a60c647b48ce10b16009c63b8d011d6a11ac7b2458b8a8a0504029831900f61d6c3b1876110821f0440088110fc21e5c1a88f4502e607d43218d0b0d2613bc2c585e71a0e3db630a85470bfd190e2a2814102e607d418c86429ed333cc2a280531e82328478f85450282014c18c807b0eb61d8c3b088410f82200440887e10f2e3d140b9827903ea3da27aecd031eda33cc0298d0100fe1d8c3e087e11e6e3d727b6cd030a9a0cc428f8f1580ea3c547b085889ed73c7438181bf1c0a13d27b4cd0b0c87152479f85010c8613bc2f38d070c2a17fa78dcf1b0b993d9e32487030d013d863148d0c9e731b0c1468ca08663340c6828f391a021db466580510662338403f8f550eb621043e88f610ea20e3c675831700560ccc2228f4b18ee342c13f8f65823e32827b1c1a719ad3d2e18b8f4a9ec301440a0875b0ec2210440087d10f2e05d427585431a161d441c78ceb1e9700ac1998f19088a1b14684825f18ed0cc60288d010a960c8403f875b0ec2210440087d10f2e0cc47b0827704f23284685847f1e953d860a081751ebf150c7aecf331a150cc6028807f0eb621043e883309eb709c413b8f5108fe32827acc14102ea05bc29f81f51a0e187438c86009eaf06546704f558db63432422c443088e33ac4228c769ea7071c1684f518a960c841af86c3071e19246758f491a113d3e6758f4d871e0d727a5c6cb06be34241c78ceb1e9300ac78c43319a023d1c675831700560ccc1988445078231dc0988c369e8f0e3c4c646c580560ccc78c84391a12) (ReplayFast.packedGroup 6 0x1fde18f8e468f33132c7044777999233a429d8760830b0f6c1a24003830a0484001476186fe1d8234dc73b0cde1ce20bac53b02821a6c0ba4003830a000c0c78cd689130e4471940038eee000a1adc6090abd0d1e02c81411e7a3b8c7754195864211941ad4003830a32846658059068e000c29d8ce109120d8c680819506422fbc0c244899a0232841a38321030a000c6708b311996050429d82771dd61e643e087f710423a342b28ceb0a120e442448439092e2fbe232846d052e342a598ccd7031e0612422c0651c651c1601a87049077154471947f18a523c723f7c3011c011f863e08798868f061409383468fb3128c7b447919d46158a3bbc12d03091db62688e66868f33cc0018d0106e631dc29c8319030a1db4650846b06a21f6441f87f1092e10e422384451a1233ac296831f007602341a3476d824206123b0c0351d1a212438247438d261a6e7518564830b2fbc0018f31030913960388e3286c3113412fc8050423211c3f7418597de1ddc6658051030a084463b8f65042231dc5f78d01030a1ddc66580030a76335c76a8ceb06c215942b38f250a1a181c6828d091d663c1403e876110021e5c7848d0b0d9a097a1b0c211108a31da108cbef1a0208440c283610eee332c001853b08ca3b943b187c10fee208441d876d0aca159c68484e30c0e1394650847f1a161a6c3888e5f1a19139666b8bef1a0208441b087771996000c29d8ed519d63b943b187c1104215942b3860708ca1fdc3b68d091e4a34147598c3702821d84400879702e607d4272875b10821d0c01380d100163be40478c5b00d603123bbcef503091c1618b850f1e19166e015807c830b08442328cd717de000c1b0859b00960144027804d1996328462d81470ab211fc1048d0b030a09c472c87c10ec602022cdc79102360d84001855d0b3601c40d8459b8422000c6808ce106c22fbc65087771a161f842aa847508f21e441908cd71662211475384e10a6a14ec2b48d071996181c10581850d621aec2fe859b0b320a2425a8d0d0e0a1cd2753c0031daa3a9c675484597de207c400876100fa04c478247e1800615740a381b08f2333841b08d0117de000c108846519ae31dc77287630ec21f0440087f7104220ec3cb876d1a1204bc23f847b00de342c29b86931cb215947928567199609c42718d050c0e051c2ac81851da2399c68687030e710d866808bef00060844232855d19e60e8c18c853900a60d4476a87df0fb233ac400883f103e1d642b28f2500fa14246828f1d1e0908463c88211023e1e4466b8bef031a332c028821117de34043f08d0b18ee2114679806f0642000c29b87911dca3b543b18ceb0f8220842b28f250ace14242868d050c0e34241b0835b09f613e468687030dae173419b86809d673d44764484580a63cdc7508ee48fc308443c888450f2208441438cd717de000c3f08cf30aaa3ba40c68d091996143429d80511e5d1f86013800300a63bfc772850d1e2e342477e8cca842332843c8821119962fbc680804f1d66000c29d87630ec21f0440088210f2e1594784850d1a161f846844ef5831a335a3f0c0031dfa332c29d87630ec21f0440087e10f2e3bd41388ee90aaa33cc714c3191c513bf62ab82851dd13b560158efd1d193b460a3820b0b2606142fe82710e221a72764c1e51d911e46001855d042206c23bbc46d0eed08463c882109d6b11547684ea7808a000c2b28f250a1214346828d090c92115c78883490b663b5434042119a022fbc001855d19e60e8c0298eb5194208446858f1519963a9c78bc141000614e43b187610f82200441087971e4a159c0b98d050c0e07d478b421180a6000c29c8f3708d21f7c3ec88cd100220fc40f87590fe21594746807d092e1424675802304213c566798cd71e2a3af275accf31a0211ac75a477784f61ddc72cc5371cb10cce18b83329e8705040ba4f1f828214ec7a64eb5800614e418c8bef00a63ad278bc5e11a0e153c3214ebd80da051c1468ebc9e2b08241058c5b07f6341a72cc821107639623bbc7c10ec61ddc7854f0f8a1a3b5a772c02700f93a9e78f807c9c5311ac1a84d03889e3d0c3f7425f8c9214b412f47bb8b261c642fd479180e238a23bacea700ed0d7623c8f148007340c7b1800282170c840854359864201bc23f835e80c301647724019898a1172001c7bb1a06152c03083630642000c032835c80073c3c6658ce10f760c8403083631a062fbc0288f17001a01bc65082770006342c2a18d0108da0e044198ee519d6342463b852308ae0d1a001cf17003200340018bef1a061eec2a5832100c20d8c5988d01070233ac2918347068a13141ac847508f21a8c25a83af0a0d0d663dd83211a0601841b18f7082170d8c1ae400397de018468180030a4633ac1c08d00800733845f787bb1e2e01bc6508f0f199609dc02881411a06152c190806106c616240d686211a0e14fc0ba87910f2a20fc41187590eea0d64232810b000601da419c0510a8620ca78bc7bb00c20d8c3a88d029e1f340c3dd854b064201841b1807106b9002629e8008906b092c408c2791d161a4a3ddccf300c2340c680837517de06a466b41959dca3c3a03fc8530f760aea004c58d0d3e20d441d88410f8220443bb84ef0012042a030cd0300fe01847b18071199601945f7806f1942012c00d8ce1032a))) (q (ReplayFast.packedGroup 6 0x375c6be8d1b0a763a3c7248c4c98ab056468d470586c61c146368057024e32546e981a91bae0dcc29d8dbf00ca06940cd8d7d1a363a3c3c2860302e607fc41d8dd8801700d418b80d100163d9a628c0650ea1313e3128ddc8e0b06a46eb8c511b56313c62887051b553146046803b0336346c0d48dd718a231240178511034a35f40c78d3718aa3254683811d1bb6330c124805902b237e478f4c55834a35f40d48dd71ba6066c68d851118aa3a3c722881b189a15841c2860708423732382c7050352375a62ac53b18a7063c69b4705831e06940cd8d1b1a6e35f46298c951d1e1e343ea87051ba5314e08e8cc300b20a5e13b829698a3026402f80c6989f0dfc6e94c4d8336346c2888564986b083c7624c2f8a7605ca1f7c0511dc90fa61f484a507dd0cbe01a832e95c3151402e86031c8605ca53ec9b1119726e424689a6918f016c71448c58cc2141a436c80309b51f4e26d87cf8ed220123bbc23504c91d1611e85168c87071c283461588ae0d222afc6cf19b513b61de8e92865f111419744d586060b4224dc0591e3d00b6046802c852f143c0ba42758a1a1592049c519066500b667c8643024200b40498c4f18ba3164235805b024e04b4626819718aa314413b85451e7a3c0c1a84093805a33e400183f303523352016ccf90c8604840168c4f18ba31642358986805b00b467c8003031e0fcc66a402d825a33e4321802d0242049c0498c4f189a315462f8c5118ba342462c40938006024c1f98cde81270a5c1f98cf719ea31d46648f2919d61dda016c02d0242000c0498275185e315c6278c5d077e21b462c846b14fa049c626844509aa29fa13ac003005a024c09082750d86049c14b849b00aa000c1f98ce9186a31d418b803101220efc0688445065e1f3c39f88c5118e1356262843d88b612bc1f34275800600b4049812104ea0a5c21e849b87e633d221ec055024e0fcc6748cf7186a31d418b80311996143c222809101a21f3c3e98e210e7e390440d84ed0936103c2af429787e6327a13ac003005a024c0908065052e0d7c093812d052a10f402a84d519da343c68a8ccd04ea338a26ac05509aa3464667827f1a19135626a8cdd18e6339466283170a1e09fc30a44d589aa331c6388cd1062e143c13d861588da3d3a26ac27712bd10f66518c9b193a329464c850f00ae1d0a13ac50f0e85024e4298065108233bc676837b1a1d00b60908615185e190c0018c5d005a317c0d48c52805b313c570886d18b20c6402d846b0a72232c1a887db0fba3b84720849909aa049c0968c4d18aa03440168f3d0e8a09d424b8093027610f43c1849e90db313c032829706be3184628827f08da28fc54082ad0529185600183f310da148c361803b1eba0d14093812d0c8604840018c9f19ea337c67d81a9032e332430a8277052a33f4686c46d147d342e1a283430a5a1172436c12719f2190c090800307e6327c67b8c3518ea015404880d1005a21bc43689890e7e103c40c85698ad213842b34d0984ee11ac1a34cfb87ea0fcc67d4d0788ae37ea67cc0651c71211e540810914811b0e03288408c87020c67c88471082000c6838cd48c2b1314291831f0a8e1b0c22e84af085a0fac30a85930c8617ec283830502920862361c5470a46192436585890d861af42f68303102a052c1474d0786da336267cc1a9108f000c67c8065108d34161d880a29a032cbc25a4cf9800638e44234cef870a0de46774cf3813a0f4c1914ceb8fe233e2670c50f0ac5335e7938c5a99970efc7494ca18dca19243714c778a520d12423c84719ea0dbc687485390a633d41b28cec90a70de41b68ce880171dbc0054847870a0db467b435f8ab20d7a420c54b06bd20fe2ab8eba907b14ec779483980a23bba41bc3771dfd20d60a28ecc8e8714ec3a1481180a22042419c05d1eb520b616e8e02830b0c7c0c2482b86e63c3a411c2791065205e028883489cf01642734815863e3c42409c05d1e75202e18c8f009013017479f4801827e398a3ffc6e91cf91ff63778e888f9b101c74347018dd21c020aac13f02a9054e09f815282b304fc0ac432f862e0cba19ac317066905be0a0816e86a30c641a84173828205ca0b8c14102e11c5e37587168e271bac38946fd8dd21bf237fc6e90dfd1c5637587148e0b0dfc38240d38f9a034a3c1c7cd0f051f9e40588088f83202c3f3474f8f821d3a3b1c7c10ec51d2e400874a8fbf20043ef47e590561f92323c83d0c8d1da642387688e8f211c3a347e3908e1f8a3cdc8530f351fee4118838837b20dc0de476590821d9239fc83f0e7d191e416864689df205c27747f9902a13ba3dfc81309dd127e3ff849e8f7b1ff424f479b8ff2127a3b4c7fb093d0aee3df82ba8e8f1ef415d41bd8f3606f2069c76901a5002e3a3800a8e7f1cfc005474b8e96002a3a7c74f0015316e02e8f44852f0c8414b428b86ea0a2a137c32104dd30de0a28ed28a2f1bcc75c41578a2e055a191c3231ce11c36377870c97df0c7c732409f80d2027a32ac6f30ca91c8637887208e4b1bc439247278de21c9a1dac323076905ae0a2816a86870c7c1a14349863e0d222cec6f50b391c2e377870a8e131bbc38447078dde1c1a1afc32106bd09060a58240886f0c9421b470f8dde1c3a1a2c31f06890d0618f834086b315541ac4b3186063a0a410c0711c4d) (q (ReplayFast.packedGroup 6 0x139c0b78dd703ea35943108d0e8727046c05340c7993e02a60548c490262029a054c0a7008a042c69b8c6d034a30a40548dd70a760e4c6838ddb0a1a374c1c58f2b018d0e4e0858d37034a30a40548dd70a7631b41b180c70eb2180c0268f43072e0e4c6be44e189f63daa1cbc10b1a6e029c13b811b19850e4e09480a6815331b4054839719de3732054c0a71ba6069461483931b7e0dd42918c6d012200940228345076e031c3ad876501510e4e29180a700da151c022838f1eba114c1c984ab0ea23b9c22ac06f09090e4e0538523008a0e3c7ae8455193201b405283eb0c3e10820a9c02707023132053cc95034a30a46848d7d021634dc0138c6d009a0e4c27080770eb61d64722860302e635940fa8c4f045a072405381531a35313e627806c814f06946148c95004e31b402680770eb61d9405347758f860c3a0a9c24702a50e4e64a81a51852009c636804d0726375c3ba8ccd00f91dd60858d370726375c62a8dcd1aca325466281a5185234246be802718da01343ad87590eca39143018e8f185e346c0fa822d014f07240f08c490122029a1c9cc551b9a359464a8cc5034a30a46848d7d004e31b43ba875b0eb239143018d0f03ea0e4a3bac1a5185201343ba4393821634dc0d28c2918da01340b9816f0a8a09dc6df8cc307263372662c06d0c4e359262acc95034a30a40858d37004e31b4026806d00ee3bec40f8c550c0e35943108dd70a760e242b14c559aca06946148cc51a1235f40858d37034a30a464a802718da013403b87590c061d6c7228d0d1bae343c0fa816f1c420fcc6df8dd3189a36ac1c78971033a0a7462a4d0f845a06740e48e951a3534360d28c29192a009c0858d3718da013403b8efb103e14ec1c485649a1306946148c95004e042c69b8c6d009a34246eb853b1aca374c1c583ef0eb61d6477d8e450c06207c61781f51a1a158c303822d033207244008d1a9a1b14440cc8d1a99fb14c467e4d09834e359267bc64d048133be1c783f31b7d328e3db829e8217042c6b244e58a62011c1a44323813a0c8a085c10b0322375a085c06d0aa631b40d28c290216328c1b1837709ca36fa651c1a5185201340c38d1b0a0300a403e410b8216061c68d410b80da154c2888ca31b7e01c4085806d189e01b410581a51852154c28880290eb639140ac8243031a35f464d8ddb194636fc41080710ebe39040368e2d0bfe1804232850109e62cc46e9849708721a1c395868899473bec40f81a518520ddc76b40c58a0213cc343406d818a375c6ec8cf700da346c28885350aca33dc0d28c290acf207c066cefb0101031e012804d00f501b66e981a5185237640368d3700a233dc0638c49194631b468687590c0603146eb8f4b185d01b66868cef198603146eb8dd900da159c3068dcd019a342463683fb1b7d159e6868efb103e33dc6ec80c51bae14d42b340cd99de330c03680cd1ac9343667b81a5010230a267dc02500f933be67b81a51852031c6248025009e01f467b8dd9018a375c29a8efb103e33bc6e6860d0acd33be3ac8e970c0633ec68d81a51852013c67b8dd9018a375c29a8dd3118e36fc6778d099a1a36ac1c68d089a1b3bec40f8dd9018a375c29a8e8c9a131d7c7208531008e3d7421c8cf7032a125a67ec0471eb933ee0628dd70a220694614804f19ee031c62480251bb214d47964cf7818a375c0d28ccd185133be0628dd71bb201c40358d3719de31b2063c0c51bae069461480c7199b0e2c6e940c79aca069461480c7009a31b40288d370096082476240c7818a375c0638d1b0a2233346ec8535034a3cb46144ceb83ea08b2063cccd034a30a40638c6d009a01f40638c6d19ee3592063c0c719d636fa67bc1a5185201340628dd71bb21d6430181871a6e33be0ff8c2e999b06946668c2899d701ac75b4ce5871a0612063cdd9018e0fec6364ccd804e04c464a40c78132069461480531bb203146eb8535026232547728759199a34dc03480c6818b03146b24ce38a460e5c0c24cdf808a341a0c2c041030933462918c98999f01c47254c9b849233423eec5210daa16223bac1a500ee30a2062cdd9034a30a43ee80c5189200940c88d370a7e333c64d8c6d03fe1dd40b94cdd80de1d4264dc1a51852326c6df8c9d198a3732667cdd9032234dc29f81a51852031462480250fba328c6674cd58a3a3a6264ec54b1939328e29f80251945334628d8158999f3a746364ccd8c063d2c0b94ccb875e1672664cde5053d1f760d28c2900a2064469b40c59bb2064469b853f034a30a4028819d1a36069c6be80c50fba05cc63981f503fe330c6368cc780ce3b123eec1a5185200a43cb8efb00fa0d8c6e983811b5601043ee40c5834a30a46e68cc51bb2064469b853f034a30a4028819d1a3600a40d38d7d194a31b404c8cc700fa1d643018c731986019c0624cc7834a30a40fa8838998b0e1c6e94ca58a7e0144651c1ff1ddd327e6d581a518520e046e94c9d872609ba64dc1a518520dd46e94c99871e0d1263ac035048e0562639c05904ee3d0a638c03706d205647248ed698c308d4180829298bf12842424c5d85be382a62cc0f51be5315e08780d898a700dc28e8c4d048e1f5c1038158989b111419941a5834a35923eec523030906960d28c528e93231c23587058e921f720d2c705024e32540d481a50336) (ReplayFast.packedGroup 6 0xd227e5c33707c93f2607d81349f8f17e42834fc58d6a141a7e1c177011a06ca7e0c08d07493efe0e18cca9c0f0bb47034fbd85e204ea7dcc4cd1f713eee17280b903e13ee617280b9025204d27dbc5f5044e18ea7dac757061d3ece0e1859c9f2716147c94f99814a3e627d8c10902713ebe25783e49f5b0b7c07d80b90269389e2d18e269f5703d422f4fa981f63e9e19b845e9f4b141c7cb818305213e8e0b185069f430b2c0f94f9f8b0e1b927cec2f1061d3e6e21587b09f3305340e94f978d4a1abc2834f9581da0b8409a4f93845602340ad81b49f230b7c11381671f1f06fc0f74f8d8bde17cc2834eb3899a3aca736c6eb1cd9037e01980de9e5f14ec7974d1985ae346277ec3751df931c628e8c709e8301447a04835808a20d2787c6771e1d3a9e2968ea68f6313243d8435b8a6a0d6a7c3c50d1e013d6e28d8f5a9c5b0c0c7164f75885639226eec4071bb93ae60138ef2998b132c75c46ed85c233121f7c38b07dd191e3768646837b050c0de4f69844a3e1a614c2f918513d261718f7499ab00dc66a439780ba0e5a6fdc4cf1bf536fe2608dbe90170e047a44093806a024a380c2dd0e01016e02d880a84b314ac7b440d784b2035a30ac52d0c293a0e2678e8286bf01c41af4c37808e30da7c5c6ef05d21c3c2e285b3096a10c42834f8985fe37b46f38f889cd735f473583109f133e0409c868d01fe12127c3c3050bf205ec70b4e8999be3a227c2c4bb082a137207cc0f902693c3e11a80fb1e1d3e0e42787571c9d3e0617f87129eff0b8c07a867d04d13b2e0bb8eca9d4f0d042668ea69efb37b46f3813904f61c4a7bdc4db1ef339ac38947a586021e927bbc3a9097e127a3d8c6770f613dd63388708993f0b2c15f815b03dd026610d821f0132327a7b9c6a90dbd3dc66f6813a9edb011475a8d369ed7172c38644eb860a17d439142bb8d4e13aa100c2ed036e0c2415d827304013da601f81e902d50f7e1e883df09693d9e015850f106d3d9618280ca9ec700a4288883681bf111c12680de81af035c67b4c2f80a230ba30ac0450c290d6e285835a98a30e6c6284f5f8aa217ea78dc5271e353d6e12681589ea3003471947918f2205ca7a7c5fb0d5231527a6c27702e93d2e337870a9e8b0f642e64f3f806e147474a4eb180363ac263ac51d18e93c0e1c68f029e7b0e3479d4e2b9c561bfa79dc3d90fed3cc62a785fe8ebb1d9c3ae4f2f8a16158a796c7a10f8d37de6f68df69e571aa42404f2986ea20ca78fc46b0d853bfe2a2806099f3121467c43998a5200ec1cc8efe9e3b164c7b64f178e561c2a78ac2af03593c4633086549e1f0a9c1344ed180863b423ddc6170a9e1eea786c05306a13c162c98ea89e0714a477f4f018a6e159277fc3d906893bf6029807c9df313e42ea4207840e13ba77ac4690d853bce02780769ddf0f041c18e989dd70bc418647fd898e0b8c3fe470588d21c1479b4ee982ee0aa40d94ee3855e04ba2ddc493131916be2d785bb0a0d3b5619283210905346625e8d189bf71cc46fd4ed38e620ba42678e831c46198476645998dea166425a4ed184c639926eec4bb1bb93b362dc85ad0a0d3b26334867b0a0d3aee27d84f10d0d3ae62df83ec9d6704d466f83e89d4f14b466f8f5d1d4302dc09a4e9d895e12ac2424e93827607663bc84da83a7076415c81d29d1310841f44c2786fa0dec6134e879b3a30141c48da89d070ba43854e7d899e37ea738c0ed04d5075616a81d49ccb14bc0b54e6382f206b2110c6a909a21c9210ec221058e087272fc4270f3539660bb82949c9717d47234e2d8d7638b2724c0ef08b5391e18287268f4f0c4c38947178bd61e9c38b4e438866036271cc5df1c5138b608a82929c530bfc38a482581da09923d5c4151049080e10187ab0801389e26186fe9c3b194417a4e098ce2099a700ce010405380e35587249c031e043d44dfd8a5e14ac38741d5836e0752380c5ab09861c026fdc2e91c451ffe26187fe9bd71cbc2fa86849bcb036c2274ddd87520f226edc6710e1507ae29381ea9bb306047654dd78e961fe26e9c5bd0b62141a6e6c2f30e2536fe16d865b0df936ae0ad823704c935f617f8ccc9acb12ac1f54d378a523d7268dc68d01fe0a5268cc30b1a2b37f437f485790ae1c4a687c3a907851ec607a845c8f5f0b6c3d786fc8efb1ec43be4d0d8a5a0d12684c8431c4a1002683cde70e2933be21780d8999b177438a4cc581da09a2661c42b090532a61d48400993f01a40104c99810606d264ac5c11c45135e42687e709ad2096412871498db0bfc6f5871298ab155477347eb8fd60ff2627c3a9189131362f587148f5f1ebc1284c498e2a1fac20047c18f82216a614c6990e251eae3d587ec97cf15544224be5876a12d23d2c17704311dfe3bf87a500ba016c5f247a58efe2fcc02c8be68eff013c028805319511b0e02883750a8a01f47508350872b0e54361462199360924664461f806e326c70e8f18872f15140b9439383ea09c4232807a85eb035c120420f83ea01ee033877e80db01b403d82f5041e359217ac0cb00f5069617a81b70e8e1e94101410b80d620ea053c02b0fa23c62049c44b012501ee053812900f5031e0fa8e5c815314ec746407b9afa031c0d28c2918da01340548dab005601ec3ac86030eb639140858d3700da0e4c66182771e3e)))) (q (q (ReplayFast.packedGroup 6 0x12f425c8a6c8507215c141510585e63f62881c821036109b6023826c954f2a9c2468aa2a2030b8c764870ea08b132c1f25019846e0b3411c904481cf0b8480c826904ce051407350ff8e6e3b0426784b4a1db051487650fd8822266a87dc3450026141a423c491108d43e611a8303051d315e11b8c569df313c477c50f792623ec449d50f58cfe099a879c66b0a2d43c625e84bb133943be108844ca1db051c0d643418a520d027e6c5291f9903c60788048a1d704240ec47798ef204e20ecc1d902711356378823509a909b616f8041008a09b2874cfb112b9299625e84bb14c93f5e1708e0d1fae0b42873c5bb134d439632b8fd985ae3f6481f4f1582b63c52871c2f121c313743bc813a94bb29ac2498a5c995b347c13b8caca1bf14fc03050dd897a12ec25c8a929ff30bc4749464984d219248378ff88ce70b5416b892a8cc7198c3395091898e42420f5ce8303d639f286dc5270ba143662638e7f0e15384671c8e111c4d435e70886fea1ab04440c08294a1a73adc09a4f759c3a0b42341c52f0d050a262648f74813f027c14450d18a5605aa815c2b12055433e264845aa19b3f9c79850cb8b8e19b438450c989a2391a863c65104810a0611882f7050143162638458a11b043484650c38cee3b1a7e7c2e51f9d430609683a081f3132417280b501f109461698250a17f41ac84bc30102ee0aac3e18ecb0596425a85ec2d70dfd42ee35184310901193e2aa864ea173170c7dd50b78ae61b8a80fc08303613b2e180817705fe3b2c80f829083a31e7c3a3824503a13dae1738f6a9bef0b9c330870a9bdf0a746fb43099bde0c2285ac2e705a142ce1558290a163057c0d741f783ee01fa857c2b50b0606ca856c6a91e2542ae35587288d3b1fec34e464d8c9a1a0a854c6bb1e25194e32984330481429e112817706023e42127c231049d429611281770602385a407c2f3101d10d621a8654a14702240da50a1828a051c0d74f4b898e3d2a84fc23b0525425e6f68de7120a38a405e9096a13b0234097509b86ea151441c50958996425284cc66f0dbd425e2ec8222a12b171481ec66d0e0d2316181903c8e1b132c386870b0b66171446250938a96141a848c66f0e0d423e6f78fb0a11b08ec7654fb185ee3ec23bec5490d8d0a0608482810efa04e2845c5210d0519ce3398506a1130c9418f8458807b00fc01e8264999b0bcc6664fc78bee3f1a843c1870445421617f8138a1070b8c33e84c70e1d3df617f8f7c920b0bfc09d48ff920a177447f46fb838a02cc682430985da0c220e5c1cb0df54206292852104d541fe215907d866e38ba407c80f0e2905260a48147043501a610f821b00d23ada83dc52b0b9d41e60bd821ca0ef08d433a86651f493d4e37a8f5284fb0be47c0827d0271409e09381b29f431bcc7d04f17807a00fc1354ea185c619c478b4e15899a0b8475046818c92385434040f785c203dc8134313862641d616a830ea0e705140a58266a0e319dc7f94e038606380a837c2650a5e09a2832c1b720c93e8e07d8ff304d608e47d1506d899616fc387506b85e60c3a0e7c1b7039d41a63558292a0cf160437243bd877a3352832c5e11c01418e250845a8d5f1abc37150618162079464c8020a0bf06fc11281eea0bb017c03182189bb304446ec505b85be098c0f48134a0b30d24272804103d940d616f81652069415e2a985fca03f1a3407f901ea0ab032c05150538ad61b8a828c4310d4619947ea504f8daa1cca826c1211961405e16f90168e2721543894f9185fe3e42825c235051d41264218de718513eb62648faca08f152435f5045886e12d276fc2ff1852042476f425584aa0b42821c58703613e460df82191c2e02f42ec813b1bd238a22dec5bd1f2140d605a81ec9f9313247e447f58d221a5c3fa5015846a40543f786f320694106756865ea07f0b5c37e503d8d761ca281dc67120731cc474150378b821cc47a44c9f8b82327a81ac2350fde0c0437a8fa4a06719dc818c0f504d540be2a786c6a05b19c43958e82a05719d40b1826aa01b075416a879f201940a6033805f025d409e0b08264a04b16fc386502382260d54243502186520f1a80fcedf1f01407625184af07d9406e2c1863aa033052c7eb501385e6404a6b2c4a11ac9405e0768fce9fcf1bd47f3501585be059c33a8266a027210c42787cb9efa1f2a7fac2d71fe940462c086e09f9f02e47e7500f82b609aa806c7c5061d402e0b3867504d53fae7f5830ea0131cbc3425007861240166f78138a007195c800c42b1db9327e1158c9e9bff08dc6ff4ea181ee3a827ffc113025d3ff60a682649ff70194097482585be08d44124ff98d0209a2073c0e701ee00827fbc4a102693f0e2c282291f853fd66f687749fe70b847634ff182b639c27f7c2df104b056c4124fed9c9e3fae3e18fe99bda3a027abc4f11ead3f9e0e182d09fcb0b2c1608642810f05e404381b09fc7058c04681b49fc3046c1344fdf8cae3e7a7eac2390ca915ee2bd8fd49fbb161c37048fd91fa23fc2834fdb8dfe3f667da884e8edb1aa43b64fd7846e00827eac6750dc13f4e2fb85f9060a1bc47e8c2df1bfe383411c85069f5f131419b8faf08b1380674082fb1c013f3e26681349f8b1ae47e246439c1a190c1684ed59daa141a718c3051c613e8611c82d084db3e841364fcd8082) (q (ReplayFast.packedGroup 6 0x3b9c18f80ae879b00bc62886cf0d96001c1a280ab06c60d6406f831f00ea15f42a48bf1028a33f43fb8439039a092c5f18ee7015f1a8c23c80af0a0d073613b829f0f66073430184e6868b37546e7838718a230b2055c0750d9e001c1b1835901be09dc2be82490a3602ac7ae8439053e07363da87b3105e180c27440df997e33041c38c5117d102be1d78eb48157008c310402f800e0c7c1b180750afa1b4c36585490d9e0b0c37986f517822f645da8507070e0db40a2814720e62b345d48b3f16ae0e541ac82490d622c9413b889e800f0c7c2c183630afa15243678ce3000e3274055802f05920b0c37982cf0dea2bbc7a7850721f62f540a2814707b207cc59f8b5704462f440e681ff112d00be1b18007005e001c1b185491ea102ae0038ce30d9e02ac6678c3c8157338c367807506c6001c1ac8c330d96312c56d8277005e008c0238621187500be017857d0d9615247ae834507ae0f3475a8c34805f11e462a400799c61b3c00381a9187e001c0d486cf1902348c00381a303521b3c055802f19b502ae00381a90d9e1b2c03a80ab1ad6188413b904c8157068c0d4855e800f001c3678ce3015e320405586cf0d96325c03a8051004a01dc012875b1c8a326c5fd819d18c902be6238375188902ae69a83751a5d001e36786cb192e15f403a85831902338c1b18c2517be2fd46098bf7033a2fec124851b005e32cc0ac827104ee1e143c4878b17d2180c3b3876f072e107401783b707b230ac0e68007012202ba003c3d9185607341e683b703ea2b345f0800717c601147ae8eb508fa01ea003c02f01be001c0554cb39d16316a640c1970322320264bcdd5185a0dd46e14c8197ee31966aa83751ac5310e6218c651b760dc46e44c6586ea0e1c6d94c43984a30641b68c1297f72fc468b837519fd0e6e1cd8db31b260de46dd47d7848e092464b43df9ac60f7c6aa47658702358a3b1cd93070236ea3a4c749180a30941bc8c188e931d241c383811b391d266d3837d1b91125e014862088a7114c612836b1b4d114e1b3837518090f7e1b38d4c87370e6c6d383651b910e6e1a5836d229909168a08d1682af09dc664407998a2355203ac07506c6091436986cb0d9e360c6bd857d00f20114023803b1902339c5fd87a906ea1e346bb8efb06b23ae46594079a2a62fec1c383751af235dc6728f03193a310c6bf8c65004a013403b875b1c8a055c22940758da61b3c03a8bfb22a21b3c369824500ea2fec6288d770afa35ec3658d8307361f5c0cb8d250a8a1d2203ac0810d9e1b4c6bd8763196601d46bb846b048a1b2c6c1857d0ebe390424b85870fad01d636786d3048a01d43b18cb31e6a33441db804f0afa0f7c6bc8ce51e0632746218d7f18ca009404880790eb61d9405581cd08a7339c0ce8d4287bf1b3c2a486cb0da615f41228763071e01d479a8cd1080a35cc7ae8b8307be0f4c6f98eb487bf09142be838f0d9e1b2c36980750ec63cd47ae854919a235cc22984c5170636041ef8df388f23b9a6c0c57d0a920fac62a8751075e1a8c7584d7380ea3cd47ae84c5186b37cc77347d78872111c7ae804519011d8e12286d30d9e1d8c6bb838f06b11d8e36786d30fae1d8c69247d78da61b3c0c88d428ec7091436986cf0ec61d6c3ac8e450c063a5c3eb8c4319c635e41f983f118ca36040338c351a851f5e36986cf1a861b3c3698eaf08ca316c1cb827103ea01ec63283fb1b023c740ce8d7f02ae339a3b1c0531dca046c64042458da61b3c3b18d42834b0b6412283f103491d8e36786d31ae635ec3658d8322aa2fec40587d70ec600ac8a481911e7234928aac6cf0da6454e0d48d429d5f15147575151824232ca8a4c6d30d9e35cc6bd854906c645228a7cd7706ce35ca8a6cd9d06ce36ca639cd731b5a33c465b8d2b04ee092414f44e98cbe13a46394ead9d5a056269fcd751ade0e045fc478f80ca1e3a69dcd3f088634ea8a5c4c10cb63f623d3c2f30f4e41aa8a4c36707022fec4228d7697db34bc1b38d2a97d72fac1b38beca28f262c2088998a28b105c4c151438006373c1248d78a28333fc1b38cf09d8f08d41528ec69a2b0b5c2d28d1520e944fe3389122a27b0c14391513b8e624242665c5b3199544e617f813ca26f0bf47bd51358eae0ada865c2b51f3d39262648e489f870aa47e14efd80523bf2846c2e721953e2e154908c989b0bf46264f5b85c23c3a3d4c0331eb510d611f843484031ea41004149899e3e2a04cc149013138ae25e8e2aa2673e0c3ff4d079a0e136a898c523071e3d72897cc0106f6306a896ccdf04c944ae16e86fc9ec304547b05129a0261ffa0b2c6c70dc103c60b280f0a0670acc8194c578922124c46f40e381c6315a893c77909b929c62ac850694db29b42468a70a24b117422d867f00820d127e6c3e31f9909b61368342a21b30048868c1aa2470b8c38751219ef21372683cd071005447e16282bd04cd44761798e7aa237007400880ba8a2f08e428b5119899e1c3a88bc2f31cd93f261708fc8a22b059402450f3847243ca889c3831b2944462e0908283d307a4738510ba216367c1b58db4a21f442c600910d86d23022885c3770706361a530c4bb09722982835c2d720d5442678b8ec298af10cc62b5107897612e44c9425385c61bbc26782d104a61c3a825c115209543f687e898c90af) (ReplayFast.packedGroup 6 0x12cc25684a7028a07e45a68b0f16aa013c2aa864f083a14bc5a28b53052e2d2c13a875a83f307e42aa8bc91646126c3cb8efb01020e2c5df42978706166a0fcc05106421bd43798145083a141c284852f03f20a5c29d80511e9a159458a8b21163209d440d429783f22e3c5e3802b00fa1d6c5db82759c42202a0fcc1f9171e07f61c08bb683f30e2c1c18b8c8047086c0ce82cd05920a3c0cf8023083a1b4c3bf827503f22b0c5598297157107e613a81fd03f109d637986f116362c8c58b8b1507be1b1c23283511e420d120fec27703fa202424d8b9e83fb1bcc37887950f2e3b8477d8f0b00fa119401586c7172d07e65a68b471ece2d12011c19f043606742998023169a2acc5878b4706ee07f40fc875883fb0ddc04041f99d2e231c5a54023833e086c0ce80230a9e2f245658b23174e0ddc24d80cd0f2d008e299819f0efe086c0ce82cd05920a3c378855b004609dc5578b1b162e0ddc0fc86c10ace07f20fcc4ad0962120a011c4ad0962120c2998f430c0620643ca87b709e206740cf86f50dde1bc4360827503f207d411282290b9e008c2458ac3158e2b1438bc50b0c121582011c533033e008c5618f251589008e27885331072008c14f42758a66067c5cf871704ea2ea43648ba48e2f2aec23ec38b173907e637886c10a663d0c30188190f2e3bec3ca87b709e206740cf81fd03f2181c115847d09162b0c1b984728917067c1bb829f07ae090c61b447d833e15a4561829f00fa008e121802302d507f65578b1b06ee09d459286c9164107e637881f906c620cc0fe89fd0ec6280a0fec3630de207f452b85e1177507f62f58f41158d07e637886ef091607e45638bc506ee0a8452187a7148907e637881ff03f207f438b8a5508fa2912245c9f713f611f62358473976e0ddc560421b859a0b24147819f095a12c40a281b30a4a11f43a485730ade151c2a5848b04362b2c5bf8b5516462e9c7948bbe84370b24166828f16b22d7416782c904361bc43b28b0f16a209ec23989ff14aa177c5284765962209e42398a528ec717745dd4749828a0b34164828f033e06cc292847d0dea1bcc20e87490a0d1d365a18b1316e2204c5bf474986420b34164828f0da61d242c38763156e2d0c5898b7516e21d345b74763895a12c4190848b0ec62c3c5a38b4b16aa11a413d88b28ec70c84369876316462c647a38b168ec709dc45c474d80563c7a3a4c4ad09620c8424582cd05920a3c37888af119a234c34c8b7f16aa09dc59146d389ce2b045ce836b1719139e2738ab906ea2e1a273c36707022aea23ec6f50de612b437885491daa1b1a0cfc19b08fa0d8c273819f17ce1b4a1bdc749171a0dec5d546d38da62d7232fcb7506e62dc20cfc12109ce11f40cf819b0312068c3a684ad0962122c1ef82cd05920a3c1b1865f0da62e7467e8b71168e2c5c5d3827708da01845298afd08ae1b823a6c12108fa0d8c25684b119f11d261bf838517151b4e1b98b608cbf197c1b483731719197e5ce837f170d139e0cd81a316c511f60d1819b16c611f40cf819b0312139a2afc55508fe1b1a274cb7100ba2d0a273cb410c062d6424d8121162111f60cf819b0312068c0a2881916c62d045ac847d16d62d8429d827516d21bd40548b5b0ad23c9440a8b650a9e0e645b3860d16bd11f629d85690aca3c942878b6516b610741cc8b6116be3d1c229c60d16ba15445b3441d8dea1bcc0a2831f0a62141a1efc5390a762d1a1ebcb9f171e0dac56143cd882a168c715439b873627042d589988737169c2d2899c868b143c1b48ed6866b110c28c865e848b14ec2b241df8a761e420e6c5df1cd902be1788e7a8157030c832405985ba1694715402f81a200cc06e876b0e9a180c3c684e702b1001e03a86d30d961b3c1b18583000e00bc02c80ab0346065c6998d2b1a7234d46698519088600dc64d878d0faa0cd41db842281571b3c00380df00b202ac05781911a6a0e045fa40df88a61d8c60940af8d9e0d8c003805901561d9442c8bf4815734ac0c88d4c80f31e1c64d40598d9e1b2c03a800706c601646d68d4d035206742298c0519e2364c01483590c4209dc65b40598d9e1b2c03a800700b20d8c1c0836700f20d6460981a907bd01e636786cb00ea001c02c8381015601e40d1819d17ed02ae36786cb00ea001c369802f00b20d9c1c08dc31b9e1e3c61640798d9e1b2c03a800700b20d9c2218079048a32ec12481cc80f31b3c3658075000e0164221838100f209240e68be9035232c203cc6cf06c615244228bf080b30d8c6d38dd500b2114c6128dbb00560d6466082770eca18840ce8d1680b306a46b1402f86c610143a4839b034606a40cb839506b211940178d6306f236b46788c73196e1ecc13b80590ee6077c310402f9a560de469a40078d9e001c01780ab00f234d2055c0ab06da02bc62181971a5d02be6288387199e2fd2055cd3300f3065c6678c42805f001c1b180750afa1b4c36586cf005e310c01d81a31eba01e48a18dcf087207340908cbe80f31b3c003802f188606a46b180070d9e00bc62181a906da01e2017c6cf0d96001c017834501560d8c1ac80df00ea15f42a483cd1a2e051467e87f70872073412580af19250f3636786cb000e00bc1a280ab06c60d6406f80750afa15241e683870006051467e87f7087207341258c91015f))) (q (q (ReplayFast.packedGroup 6 0x9456881e1186e3b445a9882b10323a5c1458b550a9e2d441fd83f115ca2d241ed91088437086c41b81e30a1a3b445a941f986ee014c0fc8af5004e3b9410d83939df609d440f834b8c0e15a20fcc37700a6107429986f103f20e4c41b807d1072142c77d81f5103e15a430385e10c020d2a1c9c377004e2c0457f8f471612153c1f88b0483f30ddc20e8533008e0e4c01381f9160207841ed8f471d862c2456e854f07f62c121c9c37700a61bc441b807d1072142c77d881f0ad217840fa86071cba0d2e13a8bcc853f0ddc1a5841d0a6614c4023855d033e1bcc377834919fa1a241d1841902b6098c1ed83d903f2086c675883884372d3c285883683f300940138ace819b01b40cf855d0366031c0118ab300ba067c20e853315820dcc7a38acb0a9e2b1c1a283fb0ad22aac40c86031d2e316c0b9839306a101b620e85330a620c7c0cf855d0366031c37a84b3095a0b2425386f1059a05140368ab31576193c2a8829115962b1c13c8345159a033413a8a57158a1c5c40c86030bd605c2066c41d0a66067c115862f186e2b14121871719462072036c19f0aba06cc066806d174209d43178ba880db0334063819f0aba06cc0fc8531063e1bd425984ad094e0514327806d03c609d461b862f04862d5c4088bda80db2d3c0368bb900a20e2c41e40cd818e067c2ae81b303f2086c20e84ad0a62051418f84a70dea12cc327850b0a6611f414f85611696207c1c580cc88fb10742998bbf0716159c792421b818e067c2ae81b303f22d1c23e881f1df6086c5ce448b83c220d223ec47d1e5d0a7e78386c483f31074193860704ea07e45a38ba100a2142c3048ba30a9e0a7c5d341f9883a14c418f86f5096612b425381450c9e15440fc8bd30c1201b20fcc41d0aa20c9c0fc8bcd16a2142c028829f8e860e2c24541f98a620c9c304860d0e922ebc3628ce50f2e2b5c77d8025177206561c58f38818f067c55b8b43032a2dbc20e80c716e2152c2a881b316ee2dec14f841d0a962ddc0fc881f1df62dd410dc38b010107e620e854b16ee07e42cd40c7818e086c5bb40c7832a2dbc20e8533033e2adc5a18051004615741bb81b3018e138c5b9859b1032207c3018efb02e60fcc0fa8ae900ce3b1467d8ad28b373cbc5bc82750c5e2e0a271c3770dea1bbc2718f2f16f2078c318907a89c70ddc2b340c78a661bc4303827516f218243078b7b16e63c9440c8603018e05ca0cac19516e2086c5bb819f1ece2ada10dc19d16b1065637a86f3028a0c840ca8b770a4a424a0cacb43028a008c0cf8ab700a206545bf8543064215741c181b3043615445bd876319c20a7e303860904ea2de210dc50f0a86067c55b802b062e01440a086f50de61bc40a285070a5614bc5bc8b7d053e191440d88190f723884301858d09da05cc5bd8b7303ea189c2fe419586421bd425986f3095a129c378835908fe155432783630d8e1af4284857d04e205d45bb4023833e086c0ce8023156e2d0c5bb8b1300a214ec0ca8b7f09c6166c5b7874d8e9a143c2b2476380a21d3640f8efb052d166e0cf8ab7033a2ddc271853b0dea12cc25684a7028a0c7c298864f16e2166c40c8e97118e2dd22cdc4ad028a0c7c25386f5096614c43278b71033e2adc0ce8b7709c614ec3a68b7d0b36078c7928b788e9b20ac5ba459b895a051418f84a70dea12cc298864f16e23b4457c80271e3e2dd2271c38306ee2dbc5b88555083906560cf8023156e2d0c0288b13043606745bb8f090f2e180c77d8819032a07e47c38b7d1da23b9457c429f8a1e0e0c2b24195843606740118b77033e2adc11581e316f206540fcc38b16e906562858b4316263c2430188190d1a14ec3a6856309c618245bd4077804a142c7774023843606740cf802303f20a7c5a68b1b00a2150c36287971df6166c5c7802b00fa0d8c1eb88110486065403b8e6502d62f1c278882308ca3b9a0cac00d00862c0c0ca80608b3706745a686c50f2e3bec3b18077833a2d3402881e115aa009403b429f8436008c0fc859b053e09d43b28b4f0a1618243b3838b16951d9614f853703f21b143cb86031df6206438b827501020e2c5dc429f8a6e07e4303822b053e15a42b0838907060ddc28587490ec62e2c31b8b988ec71d9461b474996922d145a38f3d169d0a7e40c881d103e180c3db8efb0d8a2c3c027827b053e0a5c1218c371689166e011821b03f21d242cd8b510c4a2d5a2cdc76300a220f41c583830b351d9612188108e931d8c13a87650a161d245a747658a6e158440c86030ece1b143b28b508ecf14dc2b0876700a21d0a3b3c81f1df620643b98b0f04f63c2c2368b4a8ec714dc30382750e922d3c5878b510a161d942b288191d2e016c3b1476586ee1d8e2718b4684eb1bd437782748e93014434987971df6020402886930f2e3bec14b838b0b370ddc24544e38dea1bc47af448b973a2e345dd8551083907e60ce819f15862acc55781f909160d1456385511576204c1b98ac089173c2430188190f2a1fec13c853b033e1584271869f08da2b021a2c6f50dde181c3048ac504eb078c83d41f99e12180c40c853b033e1bd437986f1028a107455c850f068a158455d86070642141c2958ac50c1217ec5634023843606740cf802303f22b0c5598aaf159614ec24d85550c06107440c8ab91d1a2b020fcc3210dea) (ReplayFast.packedGroup 6 0xb0c25384b119fa061422e81f1006103562868b68818f2d7c1c484530ac5019e02380230332019c1c58b608153142c2868bcf17663cf45d2408180560202033c0230332011c033853b00a21d345ad40818a1e1bcc377825d0a5e1a2421c833310920912033c047004606840cc86f509661bcc25684a70dde051418f85310ace019c3278b6b1f0e2da412e86830dae2db2033c567083a30bc0fa86f30dde2d7403b8b6904ba1a0c03686cd00ce156a03bc82b16c101b629886f30dde0974344845715ee0fbc5b040678de23bec40f834b0c01011e01181a103322d8a018c25b186d009e37a82cf05921bc42a8810b04321812011c19f0046031c018806d00ee06cc5a68081004e2f2406a8047023202a40338b0282332f2436287971df608ac0f08ad5004a046467e86f10dc21a6c371411986c63ce206ac027171e00ac5e486c50f2e3bec02881fd00f902a676886e080cf205c4088bc704863992013c141171e10742a78bc5095a02a40a284a70dea12cc18f864f173e1ab47cb802707f62bb403380d50231009e5db83fb15da2c0c013820f21350506054819f064e00ac0ca816f176e3ce43ad8e2103c62f0c28a814102a63b4458141e38dea1bbc0f185d51da20edc1978b0282df067c1938195005602a437a84b3094e1bbc0b78bc303c609d430d85d5045218c45e283e7194a331c576419586c60d641eb416f978e146405482c3059a05047f0859f178e0c9c25984a7096205ac021803f1606118456a83ed0496112c1e08a2a828300ac02881e115aa0f043e88e98815301440cf86f30de213c42978531171e00ac0a08b9f07ae15140548f4304e21b1c23286c3176d05065c780510dea1bcc378835908fe0d8c363827101523d0c0b7853f03ea2f142fe8625219502a60158eec810301dc0368031018e008c37a86f30de20514040841d171e0c5c05483210a0e1424295852f02be2f0c5e3814108fe1af20a0cb4d02820b2437782cd05222f242a182790d8a19143f08a5913b2168427740a980ee00c4040841d169a067c5cf83d7015205c637986f10d7a1afc232827101250206036803100ee2d34028819f0366008c3788533015215542a78b9f178a05c436082711e861e5c77d808106ea2eda0b8c465176e1b0c1fd802b004a009c5768b8f15aa2c0c033848a815300c403b8b4d033e06cc06382c90de20b341488bc904f202a41148bcb0c4a2f1452d85eb13fd02a637786f10e6a2f2a03bc06d095a0b2416684b1028a0674292804d00ee15cc2b785490aea0a440b8848101521bc45208a8d15021a645ed4171828a14940268b5d06ea2f04054c6ef0de21cca03bc1450a4a01340ce806d018e008c0cf86f50de610742838077170e00ac36986f30de205c405486cf175105c65a38ba701a71b143cb80cd9df63ce203bc4ad05921bc416684b100ee0dac066829116d6034c2c388d3115e1a6424088cc81a71bc40698911095a12c434c848111e9034e16682c9052222e2066c07706d6129c25880cd0d9e1b2c2c3845911922f042218bd8819b1bcc37880a98d7a045435f409399ae3aba03bc6f30de22d142a28077172e024c35e86bf08ca09c43698c5b1e4e3c32049c6cf173101de5a286c50f2e1f7c1458b8c80db00c40cf8ac3033a2ad2026c6f50de60c848494031818e008c0cf82c9059a15740d9806d009a2acc55c853b0a1e00c455d80770002015c5558e6905222b2c13c8093048a15841b1834502162b1a049c19f1596143c29d86f30dde206c40c8e210c060cc40b881f500f6119434f8ac10c8a0dfc3b08ac906662ab4297826280ef067c0188abb0a761bcc37880771032180c3498f43159609c42af4077833e01da018c19f006201de0548ac08063143c1b4805d0e862b2c18b853b028203fc37386f11036206440f8e210c063a5c0b98f4306a207d4138827308ca3c8c56383fb07ee179c55587b900ce3b1457084291552023c018874b06663a6425f8f770f7a034c0498646809b01b40cf855d0366031c011804d1ece0ddc0298539168a01dc5cb8195019a15a20cac37700a614e437888190c063a5c0b98f4306a207d413884651e462e4c1fd807b15d501de3628ea303290136036819f0aba06cc0638023028a01345a2805100ee1b143018819032a0e2c5c641958a7620f4066cf250c0e09d45c84077970e1bcc3788b97019a11fc2aa83590a121b1c1b1827102e9013606380230a1e0e0c026819500ee388440d8565048a0f7c7348b5480ef031c02683830a1e07e477d881f048a01da0fcc0c7009a07e403b41958706143c29b85651036206471086030d8a01de5a9880b169501361c1850f00561bd437986ef0a5e065429b85651036206440f8e210c063bec2c58e990d8a10e41db868902c2056c2ea8b4f00ee01f4568804d1d862b920cac52f0706143c37a84b30de612b42538145032a0c84283864f0a66159440f8efb0435098e21c82630d1106561c1850f00562d1c122881f1df606545ce421b96aa07e60288296819b1bd425984ad094e2e5c5c383210c9d01b6063819f0aba06cc03680cd053e07e41bb821b07c6009423e850b0a1a2f3c1c98f3888fb009441b429f83f2115c14f43e3833e15740d9847d083a1bbc285850d15b22f3c0f083e31df111f6063819f0aba06cc03680cd03f2086c1bb85670489086e20e8b4b0436)) (q (ReplayFast.packedGroup 6 0x1f74367802b0e22062c0c880df03ea0c8418f8d4906d635420c5c0df03ea0c8418f819d1b7236dc69686450d8a09e42a1818a833b0dac6d28da31a52150432286c504f2062e34e879480570c7c19081f5053e13dc27e83630b120cd4015828d0e7100ae18f832103ea0a7c27b84fd06c6162419a86cf0fba086c107887d01be1ce437b802b03160dac6dc8db70c8a0d2c67a819d1aa1062e06f831f064207d414f81fd080a361c6d28da30c8a0d2c676818b066234a41258279104622c423784b91cee097c227434b8052326c28d82490f1620c432e402b863e0c840fa829f09ee13f41b18589066a1b3c3ee821b041e037c138802b1b460d2c24b8cec86970c7c6d1818b052a0cc4125811b190d00ae138831f064207d414f84f709fa0d8c2c483350d9e1f7410d820f01be00ac1b58db91b6e188467a818b052a34b440b811b19150cc66d288111a51086e27b831f064207d414f84fd06c60d32107c0df03ea0c8418f8d7506d635c206fc31f064207d414f83630a0613f427b837507020d2c2c4834f1a7e037c00387dd1b22363c1bb821b068a0a3410785cd0662362a10dc50309fa0c8418f821b11fe17ec6c643778c8a0e041ba8321063e124424988231a4e062c67480290a36326c1249040869f0c7c19081f5053e0d8c27b84fd06960d362c486db01bd0d2e18f832103ea07f414f832f8c66037a14fd10b06ea0e2c1c08d8883eb07f40fa83350c660a7c1974335863e0c8406f431589a212d214fc321063e0a7c1b3837318050a36337831483fb07f4146432f86420c7c88641f586c613f4190831f03ea0cbc887833518350cbe0fa832f063e0c841b184fd06ce0dfc19a8c0a8663140c27e84f70a0a23f446d85a3120507d6197850309fa13dc190850503ea1194198836709220d1447e820f062a236c2e689030b463032198c32118120d340fa4315863e0c948624297a23e39420fac32f063e0c841b184fd09ee0d2c8878c091842306c28c8589066207d446f843f052e0d3c38888ef0972217c1468405063e0c848878c1b157e0c5406f80071cee1cac6118803100a22fc47c86451db61e6c6f882d70b1e1bfa14bc8fb11e2140c27e85fb052d07d619884fd06960c8414684051842302455f832f0a060c940fa848109a217ec60f88ff06ee23942ee88ec86ef10fc22483f70f9e39da0fac34b063e0c848878c1b06c613dc27e81f4866313dc27e836306960c7c190910f183616242818325041e116425084c70b9a30741bb833086970cbc28184f706420c7c192836706960d141078459098e17341988c0c869713dc27e836306420cbc1b3837f18161624607831f064a0d2c22c84a106ef001c240434b89ee13f41b18321065e0d9c1bf8c0b0b12110c15a8f6117f222c445e832106ce0dfc605831f053a001c608864504f2078c5f9818b17d50d1662b88ef091e238219ac7dd01bd0cce08d84828663235c47885a311f1086e268821a865f0d8c18f8c01084207f214fcbfd06fe302a14bc5dd183d0a36190831f051a3004604836518290a36190831f051a0dc41be8d86851b0c8418f8d9506d636ba145c2f7224d09d66fc8c9a84e7229c45b911f046a42ca131c1fd06420c7c6c2837f1b6206a46a741fd83fa0c8418f826317fa0db45ff426386f20d9c60341fd870207f212ec2a52095096e1138c5c84370c841928f2a841f1314844420b86420c7c2c3808d074107f6190831f070e0dd46c241f989e213e42e841f5800e16220f1c51b006e3ab419a41e1809e14020d0c5110ac5067e21590631985066633e8ec6832b0b742d284bd0dfd061601b833282df155440a415388d62c920a0c8c71625046625684b109022acc5658abb158209e42348a3e82170d6c5d140d58c6e01ea067c6370e71009e42c8026800b11a40028704818f189c03b40a98de61bc4040c557050a1afa03dc6ef0de21ce203bc6f50de2082c82b406780ce2aec5cd83871739019e0338abd06da2b02033c37106ea2eaa02dce9f157a0ddc5cd4047870a0db45cf40278dea1bc42a880270c4e17ea011c023008e0d8c42c8080808f016c03d804700ce008c0c3818b028a1564036852b0a5e2d8c054807716c902a60158b690ad22d84067881a80ef1bd437886070c1217ec5b34047808e016c0118187028a01da040c05b00f7008c0c38b5c80ef14c45ae806d8dea1bcc1908a7080cf008c0c3819f1569016e0118187033e2ad4011818703162d8c01181870dea1bcc29c837700ce0c7c2988ea900b63c942b4860700da1bd43778b651e8a2d7a036c60d16cd016e0118067083a155c0bf817b0dea1bcc298831f1d520ddc29c818710323a5c786846516d62d9c02d83fb162201ec57340679ece011e011818716b500c637986f10aae0a343634023804606645a0819f0062008c0cc8ab48063011c0338603103200c4011819900da0ddc5ad808100ed01b6023803100ce180c40c87971df6008c0cc806d00ef01dc5b4406d8a621bcc377825d0d121a0c22b86d701aa2f02018c0670c0620643cb8efb0f263884023853b0046066401880a900da031a06ac3ef1615031e20e80d5018d00c601880a981522d6c5b0880b16d102a637986ef04ba14bc344868308721b5c5cc850f0706162a018c405006201b4054403180da14ec0858031071a2d72085cf3b06c61592018c531059e) (ReplayFast.packedGroup 6 0x3c0440c8603031a2c942428f0906be2d5a0c6c04f08a605cc0f1826f159a03345ab818d16d903360118b3f17b62f2c2888f010052033440f426f824a078a0b9c04f17b6114c5e5853703c60e2c1c28acd176a019441d839904de2f545e88aef0e2e064c40c8b570c0607fc02b817288a71bd437985231d6238ca027c1e30536013c5e5807505521182027c555009e2114566404f97820d645928023167e00a41c5804f00fa3bec40f8511048a21645ab41e380462cfc0f18bcb08a62b3423788591ec62ea2237c1e30046114c0d842a199be2c2a0f1cb8300462cfc2298acd05860b345e0846f17b60a845ec82670dbe09243228a25115220440f1837516ae2e645d4852300d90a8600d846f17b6114c5668bc100462cfc01486f50de614841508507009a15345d48ef516ad0a862378bdb08a62b345c18bc10542008c59f814716ae09e440888ad048e0e045858cdf173111be00d82a11706008c59f86f50de60b0c166854908c215f436580070a0e2f64133824911450a862298acd09162f2c237814708fa2ea40368023167e2e0c01482710c422f642968b9907060d7c23282c90dde1bc41668115164a0a4c0f086b10ebe2f045468a8b0f6e39041508499091f12f4882448b88de051c23e8ba900da2e0c0118b3f08a62b3401485210a462f645cc8c9b0f1a1f544058bc088fb11bc23e8bcb03222db223ec023167e114c7b18acc88df09c40118b3f08a62b3416482cd16ae0a4414783591752316c3cb8efb1dfa2f02229c45316d9118637986f1208d11662a786f30de22144363846506a20dcc0038bca88a72e0c0118b3f08a611840c78b5703522f2c29d808317820dcc1bf8ba9173220ec1cc8bd517a2116438b446188de11840d48bca88c311845c144539706114c0d48bcb08c211be0c78b5688c3008c59f85110a76159422cc81b103239143018e8f09362c2c08e8b2488af15240b84453976a06a45e583851781112616582c104c9006e00d888a887f31346f48e8088530a94630441d8ce239c220bc13f0a3a00dc6eb43f785e641d21b3c2f3097a0d9a1f7c7fd22221cea1f1c3f31b810f7e16b85d685fb08c414141cd85fa07321ebc7530dfd0dde16783768783435c714439385e241d21bbc02303dd0dbe17f8d0686db309c743436b85c6376a1b4c2d71c4d0d9e16b8e8486130a7416983091f610d961558e58866312f4198436385a60d3e25d80ae869b451c20a914486971cac7b5419d855a06721a2c4d9066b1f94403420f860a083a198c2d7015d0cbe1e5830c864b101c26e43218b7e39f218fc6771f550a7e2e08dfa852f16fc6fd428d85ce1704384427585ce3252139cf830df9098e0db80c31c01086e0778fce841f17d410f420b8b823e3a0fec6711d0507d61748134835719c40cfc2e304d1067611a830320d1066e158900e83170bf4683415785e63dea00dc01b041621c2095c8051be236fa06fc48d0bad03266f68de71b9a1a3424380ff1bbd01863468dcc8057030c637401f8d121b9200dc01b00c20db40ce80c9003e0c7c01581a91a8d032600d806106e606740ab831f0192083c31b8d4a8193055c319820e80c30c7c0ce832100c235bc015812502560ad40cd80c880c30c7c0ce8321033e36240c581570056037c303862d0c46362c6c6850b0a6a158440d8061024e39146938c8303123a3c67440df86c610840c54061863e0674190819f1b1214ec015812101be32d403081271905067e0ce802b06420c7c0d48d44831706740ab801b00560d8c27e84f706420c7c00f8d85035635bc0cf85890fba068c0cb86cf1b1e062c6938d91049209e41398417114a0a5c45a419f863e0674190802b02ae006c00f81ab1ade18746c681970242049c6938cb51906066c86f419d80360d9c1bc8263033a055c00d837f06ce0d8c1908d530c6610820cec01b06f20dfc1b3815700560d8c19081a91cc236c20abc02b025a006c06f819d003600ac190831f033e364c1bf8121024e36f465d8c8d0346065c8a08bed048e055c63a419f86420c7c1b383731b5204840938197196e322477f8bec833b0c8418f914e8337006c232831f064a433c1a240df80361194015831f064a0d1409390ce8193006c190831f120223d4249819f11d1007e190831f003e36241c28d84803f0dcc1b68d96803700ac18f819b0036037c0d4819c803700ac00d81ab032e06a40cd8d3d1a3e007c3c2860318b60484656401f863e00ac00d81a91a92068c66c803703fa357428a81ab1a7a007c27b850518ea326c0ac8c7b1abe090c73e80ef0d11007e015801b0356065c0d181a903360d8c27e84f7063e18cc3ee85890d9e352469e8cd91a3e357c6b0803700ba09d4349401b841e006c00f86371ab5007e6e8801b83360da418f820f0036319c6a4862707f6368200dc20f0036066c18f801f019208a40fa801f003603241148d5a83fb07f410786310c56356a107c363084107f60cd8363063e0da46a486310841066e190802b033634b40c78d5083370c84015819b025a35d20cdc321033633d40158d51035236d409081271972322c24d8df91d1d066e190802b033635420fac3691a9106766ab83651a91062e190831f10a6000a06fc0df1b2a0da46e240df86de0d946cf402b863e0c840fa829f03fa0cbc18f832103ea0a7c27b84fd06c6162410d820f066a))))) (q (q (q (ReplayFast.packedGroup 6 0x68440c86030a22015c08f8f4316f62ec413c827707e62f4c58f8359174500b631b837b007608a431784b3094e00b402f812701263b141f5402d80360b3425384ad0c6e0dec01d812100ba14ec317802f0a16181c01182c30962158440d88190106049c72286030126036409a80b3004213fc71984830cbe00b4747849b15e101460668023000615740d7404d824e2bd2017cbb9070a2eba002c07b009d000e00280c70352000a013cb7504922ef2009cba504922dc2001c005009e031c066800315822adc31a80230de60b0c16486ef059a06440098ac902a61f7413285490a96337c14884e70231004e00d8ab300462ac455b86f50de60b0c16482cd0cae0924133801315961b3c2a4802f144a22a428385230da5004e00d868d04f20a4444f805b1435000e00280c7009e03340c8802300262ccc001806700a22cea001c023164e2cac16782c9059a0e1c1c0837500062cb45978c9d004e148c017804d15c6088c59c8291167a07fc13c889a80a3008c5938051165612cc25684a70962029c596852300a634047a381711679014e0118b2716560b24166802f009a0a4459e82791159004e00280c7009e03340c880290026019c029802f01a601b45bf817516a901b60148053005e034c16682c90522008c161826700da2dd45a5824904f2285a036c54b00460b34161826700da01f4124881081a72df45a980d317ad00be16482cd06b20a3c017407d96a6092430f88a3168a148c026406d805218d45be8b4300a23ccc00d851b0dea1bcc3778e211c8a3c6474a8b6f0392148c036850716f2233c2d288d080a700a437380d500a605cc5be8b7316e22d0c274851b0a8a01f43ad87591c8a180c0ac8e95072e3d0c1f981a480a700a45ba8bbd173a326c0298ea482e700a40b98ba5168e05d664d87871e7105ce01480531dfa1d6c3ac8e451d2e326c79b8b5317ae05c6367845680cf0014063804f0c6a1bbc378904e8027031c02786ef0de2019c00280c7009e033431a86ef0de21cd431a854b0fba064437a86f3095a129c25886cf0afa013475880131082119424281711eba046c22e417182e605c41c08b95172e208c5a24171977a2efc4118b4a80cf033c03340c7800a031c06681710de61bd400d90ed00b505c6377804f019a1bc40b885790e6505ce5ba8b6f07022ada0b8c01b00461bd437990ed0a0e15340d640c7800a033402780230de60b0c16486ef059a04840938265032e0a3c01780c70152054e36a908a818f12c4256848500460b34161826516b22d8416482cd051e2c445b5827b08da2862054c02301522cac59d824b15e502a65838249049a2be2036c51f0c52173a02dc5731eb1011e0118b3d048e2c22017c6cf08c100165b18023019a013c01781b10036008c59a8ac300522ddc37a86f30dde1bc40a380051636011c0f0875b1c4239140678c9b175a2f1c02d806d1d5202a202dc023166a14b42938b8f077a2f0a023cac301aa2eb41c38bb6800b051c0118b35158600a45bb813f05860b34002835900da2f242848bb7008e0e041c38b8f175a14b429480c704ce2f1c3708bc3178a092464d8645115614f42c68206808f2ddc5db8023166a0b0c1668047171e14b41338bc70dc20924512404780462cd4629811b160500160118b35158600a45bb86ef173e014c023807d0eb61d647108e451d2e326c5e38005171e14742c581590872090c27a8bb70d923cdc5e440058036051c0118b3516ee1bd437982c30dde0b3466f852d04ca2c0c2838689048e155c21c8bc9000a2eda023c6ef0de2033c02d402f80462cd40668b77009e0b0c16680d5175a049c090826516062c6c123804710b200ba023cbb7163612b42588047173e120c2358a22805f00bc5a6411f83fe015c0ef40cd809e0ad476040a9978a0fc45cf405b80b62eb45618371173d024e25384b11a1501765a483851695013e0278bcb03c6069c5b6404f809e2ea418c81e300462cfc09f84ad0de212c42888bc106e601745ea809317b612042348a8515020aac2ee85e30fea28fa049c04f17522f041b981e30de2047c0548b5702e213c406686c104e20a1c0a98092819b013c5d4805d17aa2f041b98023167e14e40f184ad096211942418eaf024a03340148acc823f0dcc29c8023167e1444366856517b2206c40c8e451d2e1ea44638b0b023e2c9202ec04f17522f041b9853903c61bcc25686f1096201745ab855302e620fc14281930d9a1b1c5668bd908ca3c34790882a82e7006c37986f5009e2ea45e0805d16ae3aa42a9814706e615740f1829b095a1bbc2588bdb090211a45418a810dba19d432b86630a5a288c53f8b99088211143d78231055628fa02ec37300462cfc288805d02e62f6c7808f211e6d05ce02e8023167e0dcc29c8511048a05d440c82711d2e1162066c023167e1bd437787db0fbe391440f88010342072430386090b9e2f42027cbc1009e2f6c25682c9059a12c40668b9902e62c94242846d06be2d5c14c827f147e0dfc1c08bcb072a2b320b9c0cd009e2f6c0b98cdd179505ce5cc81e30a6e1d8408f8b0a819b013c0b985590a962f2c0c680cd0716048456640cd809e05cc2ac854b031a2d5c066826f159906365ed8bcb16ae12b416482cd09622c94242829908da09fc529834705421b720b9c04f17b6008c59f84ad0962114c5e5851102e6) (q (ReplayFast.packedGroup 6 0x4840a380750d96350c6588d631a4635b463e846d1edd01d60a2826b0dbe051403a800711461f5c66d417f85ba0f320bdc2b702fe05ec655417f84fe05fc68e42b79a8205fc65742ab88323f2a150c7150c16137214cc29d056d0a461558fdc851f02348214287822a118a142c4d12159082e113820a85071bbc1748e0c85031cec7114279853a0a0213bc5ad04ee1c9c25084ab1c460b042ce4277857a0b1c71184a50b3909c6049877084df1adc0c84267881232a212fc5f50e51093633e8c588497102c207898a848f05dc72842458736247c49385a3125501de10f8077043108ce20389b6840f00b40b68547073907fe18f87f72065079e11a82a504d1078e2e58fba83bf071c66541dd899e038409a41c189760bc42d581a88037007400b801a835b1adc359802c83530b5c7ed41a789721d4c6df41a5891a109c26c81a184be11420cbc0ff1bda377a0c9c335078506462688720831f133c73e8e8302e6436a0c6c1dd03ce0b420c2c5490ca200b20bfc27b04ee34820bdccaf04f2329a045c08b010a00820bac70b09421c94706807a80cf13e4153823509f613c4033417385ce37dc8468e230b6a00b20b8c54f1c46164c017416d8b261544016415985ae3e720aac4b909b5054e3bc84d881cf01047e683490a5a1c3a04ec595013a0ed200dc01b01cd052600d91008283006c7eb411f8036436208ec01b0cc5046600d870c8217006c83b40f380363f1a06ac01b1f45034e00d9060819b006c7e940c780363f42054c01b0c85029e00d8fe48133006c80a409380363f1203ec01b013101ee00d82ba80ef006c782406d8036374a033c01b1f49017e00d814880bb006c7c6405b80363e5a02bc01b1da5014e00d8ecc80a3006c2d7404f80363b22023c01b01e500de00d81c08067006c7544031803639fa017c01b1ce500b600d85068043006c010402789a21aa4390401380ca1222002c5110fe63a3a001c4bd07ad00060028859003600b4013802f000a051c001855d019a008c37a84b30de612b425384b10002340429c8013006200cc2ab8507102a14240548ed710323a5c4638f0d161a04745584033803612c42598023095a129c6808013028e1bd437986f109022a0454286e10a5a3aa42838b3902f617ac5054031800a00b400084b10966008c25684a71a02004c0668003004e00bc2ae82c3059a00c434684811502288c89686e08063006c002802d000212c42598023095a129c6808013000614e418c80cd004e00bc0a3816d0dea1bcc16186ef0de20b3459e8557107e141c40a85090a52099c76b8b371142289c5148a231032120c35880ff1d7a285c82f82f913a60a0c2d082330e81004e011846508d211ac59e80311619000600d80cd00060014013802f028e008c37a86f3058612b437882cd09621444009852d19be141c13285330aae1594240881b1c8a00045148a2302b205fc0198a170d322c22000c01b000614440668005005e1bcc37a8147004e004c29685070a66159440e8e4110323a5c40d8e450dde008c16682c319be09943448439096212b42ab84810cae00b43788037008e3cdc2348001150a2a0c24a880102f612f48958a0b108601366f38c4c808f2dc41238afc806f011c5bf40138036000c28880cd000a00b4013802f028e05b42ae80230dea1bcc16184ad0de20b342588267006e14a428385330aae159424086e110322a045468a251d2e05fc00988c7148211a417c82fc806f008c16682c3019a099c0018511000a00b4017855d006e2de45d08bcf0a723b5c124881b103228947228e970dc205644638001163a0d442328030806f03340018511005a00bc01b8013015214e476b8819103e3a5c77d88c7009a046c589404d84923bf4590811d159100de01182cd0586033413380030a220014017855d144a1b84346803702aa274c72283770456206c03b8ed7021500de378802f1452287c17983131b9900b6013802f000a000c066802316662dd4288804d173a3b5c40d8e451d1e2c0466f8bbd193600a40168ac0804f00bc0028003019a013c0288b8d10b2008c59980370a221bcc3778b9d18e23b5c121802710363884722818519aa3cfc21c86890a4e2ee427685a70b562d8402e8baa80a300bc0028003019a013c02680510a22014c5b78b870a723b5c40d8819103e391474b8efb1d1e231c77e8afb162a047455c405380a62dc429c85111ece3b5c3b08ab710322be408e8e970281014e28886f3095a1bc4258861f00a6016c7b38ba500ae00dc28886f30dde3884722818519aa3cfc0ac843904861a242938ba109da169c2d58b5d1736017631b8a8880b7144437984ad0dde12c455d8ac918e23b5c121881b1c4239140c28cd51e7e10e434484f50a4e1b245628481159616ac2348a8280af206c7808ba70d9220fa029cc53024e063c57b4051804612cc25684a709622cb46808f671562063c594404d90b20012017c003000a00bc42c8b9d0aba00b4239402f87160dcc42c8abb031e2d72016c18f16c10016001855d019a008c0d884b3095a129c258800500a208a401681271c7a017c762402d809e0334001800500a200b431286370c5e181c011802f16862c9c5a78b5106b6206c7228e8f009900be011802f16722cdc571850b023d00be29d81a1103620647228603005e2ba4747849b15ba047456f402f8a76) (ReplayFast.packedGroup 6 0xc7420f8185035914662688433021e120a1ffc3ff0d52145424343ff89a20dc428a8483090e12bc1ff4515822602dc23bc11b02f50ffe37784d1099e12d421886b708ee017c1ff840307b60e84098831d025e0abc343440382f603b434385c50a5a40721b8c085016e0dc21ffc39f06721a1c0768ee2816f02cc05b802082e31c640b8431d8a42147c22b431b922623ac25c848d121a23dc46184031212103c18e83ff0bb21db444e419382b2222418d889105d239d42cf83bd08ba242c1cd819311b90c6e444815911220ba473a859f0a3214541cd88bb03270c5c18d84bb082a064c7c2451988ba220a28ac45d09c7138c4414511864a0cd43e6450f8976216c1fec7e706490c7618887e907f9056637484bd06360c743cd87c302b221aa286c8f3091a239a028c41900a1142e43b848d10e9142626e840d881a1c52022c04519be34dc22b45078e62015c35690528a0b3f3422b44ff8be209ba1e1c6ef07c20f0a126c4cf0499100e268831906361cbc7258027113a0bc42ec80c308061d5409d43fd86320c6c1fe44f58be2009a1a2c87b09ea13fc18b831b10e612ec2038505068a05ea282c4bb062e0c7406d80ef1a0621d227fc8910a0a13fc43d4505897a130c46c4503897212ec46a44ff8dd213fa27ac4f510f6224418d831d0dd212f43b48805056d13d627a887a8a030ab40a3c177028d13d643585030a0a142428382e9062e0c74471890b0972055428088050e56084427a8e828a131bac28388e3097213fa283c2e9062e0c74190906d0e62195c47384b906c2136a281c5030a0b0e6c444450389c60c5c18e8895111221d439584b902aa3a0c402865721dd138e20784e28a03243c1da890681cf0ba426780e702f6011430a83490a52115a27fc31d06361f4a1a2c0a5068a0f1219fc33f10dd0ffe17d83fe89fb38a4206c3f512090cfe2068882808f011c010833f08b513e633e879889ef11b47c044e386320c6c27143ff81860ffa27ac657089913b611a82a51c5910262048c4889d3195c37f859f1f5d0ffe18c831b07fe04ea273c7570725138e66685dd0fd512fe18e831b093e1e0c09c44ad85ae3baa253c46d0f4d127643984091105126e3ab81588027155400944998456057c2bc81b483b7076c05d41ef837e0afc11d81ef08b200fc010419f846a067a24bc22700ba406a21ec5c10e5a39f2155c31b063a1da2028c337098a03bc72482ab087a10bc21680510166022c2b683a4892b08943d2448b85de39ea244c2c51c1d0a863e487e70f86379c17984bd05420d621f8c61308ad0a0e2d1828280eb01d41f8411d80ea04721f9c07507e509c603a8270811701d4045416d80ea05b20d6c0750359081e03a820682e301d40b8417380ea05ca0c7c075031d019e03a806682df01d40b7414980ea052208fc075023d046603a8118821701d408540f380ea03ca06ac07501a9034e03a80d2813301d404c409380ea024a03dc07500f501b603a806c80bf01d402f405d80ea017202dc07500b5015e03a805680a701d4029405180ea0142027c075009d011e03a804688fb01d440a403180ea00c2017c075005d00b603a802c804301d401044739bea1c2a155c2ab095e41f20a2c2d3223901d60a2807488df102c73d436d8b4a0db2101c40f0bc2030c10190e2870712ec145402b8bc200aa1b6c40f097a209a1afce8706da372c1c18c188507130c0d44145850608a40a2887906be21a2141c145111e21a47f68860828f379c6f681470271097e25e84d71b7d05160a2888683ef37b46f39085028f346c7c04145850621a415a814510c60b4c175830f0f8637b46f38ddf027603fc0a38865053a07dc11483051102378c4494147828e0a5412f868d1b9a224a0fbc86110d2051443182d305d6051c432830704621cac5c081f71a4911ae0af905e88d3132c38744638c7e164c3204039836600e40d741e18476390a03cc07903c11186352823d05250f86268842b07c20a22003c6df000e1b9222ec66f207111661138e0a88af0ba488c440185e20f56802907486ef188c39c4125890e04941d042c989a20b2208ec72f20120ab435585ed0be2047436f410b854e042a155c4c505550636011818c8593045485442778afe10020a2c2e30289097e35582c8830b1cb413b414b8296061200dc30504bd0046008801a83330b8c0cc40a7858e029a04ec3d501390b0e161837688a716dc7df41d185b20742069c0b501a508063e4820088831194423410b8602042a1a0c2ef201909b61a0826c81330a9c04c4401855e3f8a167c2b32185029e16780a687e7134473381df03590fc626881ad0e490f5e3379000878703bc0bd43bd8e563d2a1dac72d20490e6e33782e901de39d47d3845f0fe205ea15cc1bf2171080e177849d0802080c3f682b91f690cbe19784da87333fa440143978dde42d21cac30505a105160a581451c110dee1788def1f610dd6346827884170b9c1054373897213721b8c12702f50d7e4478881081e0cc21adc0c30bc210246344359897a06a21a8c48d03b10a1e1568286868f046c24342478546091a189c29d05fb0b5c70386fc8593051c0a5830321650aee25e903e80eb01d444342b7897a136a03ac2b500e907d625e8fd880eb01d4443417b899e07d203ad0a100ea1b3c876814702420a540bd886480eb42842c390ed024e))) (q (q (ReplayFast.packedGroup 6 0x98e2ec82628a7b0b9c7a544978e621704146908d0cc2125a0c2c5f5030a392c25084eb0d4e1a8429e8053207914fe846807a89b312ec249832909b20cd619a83c68a7b01ec89e453b86020ab486a853a82a302d4010414f829e0544263453b83ba0a4c05a823b004114d609486e087e3157436a83f083d3133c0768671056644fc0f4817a81af14d418282e90dde40b439585311d0639f4330866d03f203cc054868501ae090488d817a8a7315241d0453185d21cac741909502321984298453782ee43e229ac72b211a05cc6fb853181e61a9c89e40e9885e03a2293c5c70b6a00b2292c2d307b914767b485f5060a160c3978fb70e461a84036451b82f2020c857451980da18ea22cc06d00d21162274ced91059131e26384e884b717d41828227037e01a412d450d897a137470f87fe89df08ac85841bd837a13ba285c6f31ca9105e0df82251f7500be01784168a0b00bc3a74503805e1cfa004c02f001113be01787be89d300bc3fc44e3805e13ba263c02f0e9512fe2e180b91ac907466f886e903a23a6a15cc227057112762c18e5286db0b741b6445585b60f32206c4e90df907be03681ee87ff17ac2038c4e87f70acc80543dd85e6378471c4267837e42943d285d9017a099a1ecc2f305aa378462643d1897a0ffa1cbc05d043d0ce620385eb222d0c8620785dd222d01662078058823f0ce419089ad07a20c8408f8e7d0b6a171c2cf8f6b132a3a0c19c843d135e133c17386f11f0a20143f1839912760c140df839708e603cc6ee8271014a035c0bd4321935a26cc08f8321135e25dc17882d7079a26547e7901701de25444d0833f8cb607d2190c321081a0ce2190c4bd023e0ce437882e507b224ec18281bf05a225dc17882d7064226bc2078e7a864306fc18285f5044e13ac70b80690ca2155c0368458823f26b419f89b312ee0bc44918339064226bc83a87c30f9237b43f3813b1f0a265408f83d18e5626c208fc97705e2248c4d790750f921f9c3e38829067e26cc17483391cfa167c2d983d112760c1420783110c2212e42ec83fb13421c8c08f80ef0aaa05ec1ee8db287a30f444914321867e26cc491897705aa0ce43968321132a12ec20380ae867f26b4491897705e20ce425e8d15135e0cfc206c72f13610cfe25e8923067e26541ffc7ff07c7387c192433f86720f6449d897705e2248c25e8d15135e392c25584a10bea0b5483a81a9015e0cfc3e1859f080a102c6f683e50c72261c09d838f07c50f667f6897687a302ac4d7433f85e241d405787c307ea3dc219cc9b5067210fc49d427d85fe1bac6f68de704fa01fa151c23505463b2a161c1bf06021fbc7c88fa10586060c0364339936a0cfc19c41e3837e08940f1433992a225dc16983d113660f6419c873113610f6617f895105a60c3c3e487e7135a0b4c19c8e7d0b7e26541e9c4bb06490f464a88977135a0d1617f82d3061e1f0c6f387151bda24141fa833081d303a483e433f935a26d419f89b30dde0d144d7897707a2248c3f7901712ca26547c28803101a3df489a43d1936a0cfc4d9897705fe41d43e2879f1362133c17082b3227e167c076841d1f3204d21a2c33f136640ec4d842a1854241aa19fc2ff12ee0cc483587c31bda379c20643399bc626ba18dc67105c6079a18cc4c700621c1a18bc6ab1c0612a418b868b0d0a17c42f68053207a00b218bc23d1e210aae8288f490ce20acc02986ad0dbd05d63778ea11e920b8c33884a3094216e42d6817500f60b1432a87210be2014a103c2b30cee160c37241938d5a1a8c016418f88623f520b7c5ed030905b62e3870e82b31aec00d402f805e21ea0a3c52d074101d60448f8b01060082030d075028e1f0a017c15911222224435802f03260d14030850b10ea124c437835300ae138a030c02f03260d1428582f30dd621d425c84bf055603fc42a8061090d00be44a834502b2064c18d802f040d017e39580271cfa15440c7402f8a16017c17484cf09a205bc0b6835300ea1cb42d680531d0600bc2188e91090a027423b407589a20c5c2e285b3005a01d40d684310e06121421a8514831f0ba439580270232015c2c9818e82db05bc18c84d10e5a16b42dc8e83035a06442a8816d1c66192c22a43198632017c18b431982de0ba41da85c50b660c6403ac1ad00ea064418285510bfd0c6639590e682df017c73e872b0e5a0c5c87384d1099e1bbc1aa831902de0fb218bc3170a06107c24e8b8909ba0aac4024319875e0ec40ee83cf016e043c74e81ad063a3f020eec2e902f60774075802080bf0ba4073804506760e3402f8e7d0e561434268835506320ec41e981dd00410c6626786ef07d605be25a8433016d017e02280e707a205bc39587030a1a13441a9805e82df3f340bd80e70b660f440228339099e3a0c0b7831909a20d4c748802c863301141c7850d02521b8a103c2e9040e14343958e831cfa0c6407383d91d4e04642b886a70dc604b41d14319862e0c646c94207840e0cfc022c2e9008a3a9c282817a867f146417483ff076a081c18b8319067e361228cc2e907fe0ed4103842087ff081c07383170632106c6c2833f0e5a364a103c51909a20ffc073851b0e5642ec7418e7d004e19b42c982070c32107a28dc319062e14641ff80e7170a140c46082f1097e03fc243808d099e0ba40b883a1073e) (ReplayFast.packedGroup 6 0x213c6f387571b9a0c34346829b090e0e440974137a1e225fc4a4897305b60f8c37e4095800243c404a89c9133e26ac09b83ff12b504de04a800121e2038c10280c30ac2251204ac025000243c40e4833b076e0bcc1f38095133a25641698137061a0a744b6811506ca10fc4a1413787fa1f2204ad0f1076e0f9c1798095055a439409b4095876e0f9c87887a705ae0bcc1358419202609ec3488697057642f4186880f0a261f0c2c68ded04fa24140a181fb012a06f220cc96112c6251c1ffc3e31b7d0f9e34686b11b9a21743ab87a712b20a644b643b7a1e225cc1f180728677009400090f106760edc81182150946128403580ff04d626747c4880306490ede878868d1b9a216c42e87e70eae41ac192899c8677009400090f1067602641ff433b80020cec3469023042a01ac07f897312ba101c145433b92e6257417c8f79064909ae17982d7210a401c3bd829b1be20aec32b81378dc21b7c2c0873880e725d44bf8dbf129100960008025066601ca040c26b051101ce012800121e21194873813709b6200c402880d1bda37c43ab89c7210a01546f38e2912fa157c4e24025804a0b9419d84c901f20a2407790010a5a04d4058854f00e63b3c32690231c860542039c0f905ca132407781350162153c80080e3042a19ac0458355204601cc040812e8677000487889c7067627144cd83e3068d0cee00090f1076e0d5410a84a309423e24401833a876f00041db868d20461f6410a43b7a1e23e0442d87e706771374203899a842b0b9407680e30acd01ae2518c5e804b0b94012806b042a132407790d2842b02f400090f10676081410a8904875f37c44e2834792ae36fc4d3433b81c6158406542059302267c20390e2804b02f400090f1004a0814199c28901f209ae6869000840b439c09bc4db100637b47fc89051301009605e82e5004a04dc14484c901de03e480081351d9e02c42a78486826f0814346848701fe04dc10ac9a70ef637c44e28dbf12ad081663689c6804b00041728025016202d409880e30297153c04fc08b1dc50246278854906920e82012cfc901da04d425184a10906120408a812102461a04324826b0472139429c400181723f3c04f80010f320094048829f0cc219b40f1860101d60384229857906ae00b2048c0250f32172c7b58fcf01720b9439d809110b23acc31b86331f72409a048c0251ed61cec3cc85cb017213341aa835308320fac1f483b1075e0cec23e8021021e3a72012c7991ed63f3c012873b0d920d1a012c7990b963f3c05c802519be331480e84ab066500962e58fcf0172133420c84bf07d612bc1994001813e3f3c05c84cd076e0b940e48fb9043603ac093811b01c215e4000835706aa009404887390b86052c74e83ed07d63a9c319853482971ce4266847908ea1a8c2c48498812307241db80b91f72086c7e781270236000404f80eb01c215e40388355004a0d5c2668091015b3a7436f8cdf07ce163c1f6409188f211d43518589005a15f4372852f0361009639b90e7029630946608c47004a3bcc048875d0159000605c809f1f9e03ac07085790236049c7dc901705ca121c0398557042a3d843518e1d0b6e173c0008205060e17547f3873909331264016420585ca081470545d58aae1a8c2db90171f9e38740938fb901720b941838fe7005a15f424c8e890dc9173e7e7811b090e3d8470e812702f2173c2c3873908320e8a2dbc5c90b6e00b22e7cf610aae0b941838fe72196161c23e83a08af315e401042159f9e046c070812701d6027c10a86fb004205e40394215a02e25f410d89a7138a255c4a08f831b7d063625e84b91351027e04f81e30195027e7e780b9099a027c03585cf031a3ee407580e10e7200841d8821500020d7436f86e319be32741f3421581721334172821500460d7470c45cf831a086c4d3897d0972271c19089be842b173c065418d8572032a0a5d0e712fa271425e8ff8813f3f3c08d9017017a0b947dc821b024e121c06581bf0baa008c0af82251f7616dc0c9814b013e08547ba414b8b3e08940af81b30296063417589a71ee212e4421897d217a27122eac0b905ca173e0df822503d916be33887988b4310842cdc3e71eda0faa2ccc06b090d09b61728ea704d9095601182548767028c74e83b30325165635186c90a99163e2e184208b1710141d245898b32114a2bcc0371a09079622b85c70b6a064c0f2802c8a9b149c22b41e58862195200ec01d08662f92069c2af1fde0b3416280ed02b611247f8817b193e02c405a873b028239f404185b503ca034c027854d1e2915860df82251c0a15e481a85608af30abc112815b0106398a24dc49b109d15ce25d84b91521153e089854e8adb196c88245698236159e09a8151816205422b2c2e5037e0c0428585650e763a0c73e85c70d0d15962e0820b08ae14bc3434563814607722b0c0b100410e7682c839c8abf379c7c08ded1bbe0aec85e84ad0c8a144c7be80088abb3a0c22b85c10e75156e0df822703d9155614e865b05f9116611381bf09a20c142fa801b0d661adc22c45538bea1db22a7c10f0041152e202834d01160d541cf45398a721afa2a2c03705a10ffe49982fb01860ffa2a1c93312e625fc4ba89491b7e030c20383a91a11017e354805f090d0ffe499898107fe25ca06bc4cf01ad150602e822900f9)) (q (ReplayFast.packedGroup 6 0x1cf4026802501a608540068355010a0e8c1cf85230691034e07184d105ca128c241835502a2034c0df8e47019a059c0f98f1b0a52147c738812d0749009607180ed022608540a884a3094a048c09080f108fe0092078c4d10e4a1204163830503b90136078801d815a000400e843d031a04da00ec0ad0002134400e804d028a03140a386b30d6e06b4293831d08ae11f42978fc1083e02e47e78fb903c6050c09391030905051e0a284cf09a20b9481184851d3a10c4219815102d2051c2b1404d815a00040c6873d009a05f40e1ca9909b90076056800109a21bc417290e70842070c2678045018a0884883801d04be431c129827c84bf02b487381c30842092c4b581450409094e37881bf0729088605c85cb07d1081665e84871b8e09fc42c8d308387063426d817d875e20120a9c2e5004205440a9416985ca054401b815381d604d209bc96b12fa269c4ab8555138903c680b80ad21ce094a056c001015a0454143817d040902b600086a909a20b9407884590e5e032c27a8027044217b4163816902a602b412f8136815b02b47e7841a82d31cbc35490230b02081409186e2826f0004078872f04420b1c01385ed0bb213d41728459019610f435484d102a6121c242820500ca10c40068eb10aee1b8c36e829b0cae3ee40c68543068604dc1af82fd12bd054e1728113021e054441d8f552176028c036802d0a9e05a40f940f180021aa407881530842107c8118fcf02360812078c6a909a2414407680e3202e0fec159825f0226048410a81510946129424080f106a600b40e181dd019a399a0eec0cb03ba028c88a854e81e3097c13680f084bf0acc07686a9090e3fec10240f181c6044c090821502a203c4192415380021aa40a99023040a043c0a884d10de20b9408d812102463f3c09a84a30902097c0df830505a20bd667b8fdc84bf386c0eec4e5071e440a0a9c0010d5213443788153099a02e47e7811b1d3a166a0a9c00105ca07741a1832502a6044c087856882a7441c12580010d521344172805f090e1214102813710b20d5c218843302a609046e38dc9197a34c412f827f0eda0bd2192c6a909a2128c252813300d61204089810f0a9e20ec01b876d20a9077635484d105ca003c00680eb016a077410281350246128c2408e330ea213ec27886890dc10c864b089630652257a0a9c34d031a054c26e8805101a37c43ab8073217a12b42d18969053a2552186c5850456190438c863c85eb2574137893084fb25f413dc94104df030c7fc425f8de21c747f382d1037e3bc2129c73d0467108c1a68dc884130ad409740ad8d5201ac20d842101723ee439780ac840b1aa426886f105ca01ac2428e9d042a10c42198151026a03ac010803701463d94065872905a2085c14382f4828f3d9406587290bf2396c2938e0a828b044c087815108ed050e2018798802b133c10a8113002a038c07684d105ca1acc35b81710a4e052473e81c30e36167412984af025e120c0458be6818b16d4062845681a70abc7f88fef1dee0b1427987251e621c9a026c4d105ca133405c8fcf202e03ac070811b009a0c1472385f7082e1c942e481ac809b2cc426886f1019615e402682c701a61c7c8118e9d0b41034e229819104de06b435985b702be07ca026c7250e4e387486640259fe23fbc0468ef70a42051a000c001009a267c25d8981004a271c0f4829f12b6270c1698095882a02ba026c001004a025402683d70aba199c07c82f301de02040bd80b10a9e266c2878dcd0e2a1a342ec8e9d090e0d4c01885271f65024625d899a809b0094026829f0002441c04a8091028a000404a9107004a013414f8091034e07a417280d3037e050c08a82ad1ec20a1c180853b1d3a156423080b10146149c10481f0834f133c356859502e5051626e8f850465050e1908969028a2552069c321067224fa048c321133101360128001220e02542ae804d21ce02444cd80d30aca050a069c96b12ae05141924091899e19a40768215001a044c8118355010a04bc04882a50d7d01360009107012a009406981a712d615944a0910709b6013440141a789b6255c0a2c2d30379034e01280e301a5050e21f8940812b00044b984bb004a25f414f8e6b12f500960008095028600944cf899108220ccc4ad89c91356124c12f4025828602540128001040a0ccc87881a7133a25644c784110289069e0d381c99ec2216414341a7834e054c0e482d7202606f426e8411130a36fc4a541bd85e6200c3e5880c834f0b5c17984db065e06f40d3426b82a207c20d3c963034e251a102c143012a0004878897f12e225244b982db082213744028df100e607ee80186fc82870254012800121e23e6c0a18981139226ac4c882d70926175a0decf7d1005050e0008025012a3e6c136841b026e050c1538824826f26a44ce898f0652124c09b4143804a000404a8f9b04da106c0a190f106ce054c0de81c992c6124c4af41bd85ae03b4809903f037a104419841bd930a110c22384071909054e4c984931305050e04a8001004a3e6c878897512e225cc17f84930822054c7bd80ff0d1a03b4159848700d604bc0328214826f10446ca4095804a000487882e5012a132407c8f9b051203bc8008135064e195c05280b10a9e04dc0de903f028621341fe899e837b43c4288899c82870bcc16b903f1086) (ReplayFast.packedGroup 6 0x74e0e9894103d2250a0e9c94103a63d6c7cd811f063e40ec1038a011dbe285218fcf5b02ca28047d88ded0f8613ba0b2c67705663fcc11c8fc91f363d6c170831f077a420c1cd87f103f2161c0b241d39282074c30383ba83a724e448a84b9045a03b415989430ce20fec0bd902d0636115c0a680a50b3e3f340e9879d0f461e7c3f387c509b612fc69d82f71efa41d450343cb87f21f4a1c3c4b1070d076e4e584d713f1026e1e58392807b0a9411a82e301da05ec26a8265007a026c0ed447f89a211fa277ca050726274225fc4bf13e91386084828a89af0b54263c4b90bad12fe1c989ca87bf12f41ef4039835e00e486844b18e5a1ff2257c41f02d6356224ac16321e90db64bf891b06da25ea23ac48d14610f662ef85a70f550e1e1718386874f132c2e5816c839f0b540e743878cfa1ff4836873a870b24841ec89aa86f32714494836513350dae1598677059e3b1c37286df04721df20cdc4d7074d03ee33b80fb03350c6606d8fce85031cc4265836a839708c416c87c503961eb41274047898a011a0e5c6e90f861f1403f8df1039509c6086909e847708ec136c24704da0e02123c379070a0e1c601423ba25e30520c7c4e11eae1a220c1c5c70cf2115a0b7c5bf0e5a05bc1da8319057a17c439185490c71039611d80e519dd014e396816f04e2014a0b8c7bb0a2e03ca0b6c2e3227e0a02027c4cb054a013c891816d048d013e17183050cf6013a049c72b212a0ef43379091057e0af473785b300f600b439185470db9013e334809301e639440ef8183009d024e265817103be024a0b6c5b30b8a024a0acc30509a211d439485f90bee05b402785c5031e056223ac2e9099e1acc35b817102b2077c2e2816c807f0ba42678dfd007d0ede156913b08ea4262029c16f0e5a0c6401885b9092a014a1a1c72d09fe0eda146c16f0e5a0d0c34586b9051912b62be815f036912ae18190aa893b104c8104499a11e0e4a24ac0930e89120e82487fe88130ea42ee840888ff1cbc70142c385be0b0a23ec69904f111e616a912888ef0c0428543819b2e37141c08c1685370a6c256441985ca094a1d7ca11142606544e743438e5a05bc1d7827189e209c2146c6b50126014c1a142718be209c213ac16f04ea0a3484684190942198439085f10059006e250801a880f3ec44ea437f880e0dfa22cc1c508b1114e32b82ba8777250c4a0903b127d09a616582c104d1099e05283bb08a50896112826688eb16e42d6805a88e7160c371446b85aa0b4c48b443188623c42230c2290be641e222cc3011d55114e6f2817a888f0c9c687444390861ffa102c72d04090db62f0836c883b35f43e08ddc87c3105449f41e193821ffc49340a383c2120201bc0370145098637883e084ab098412a44198e5614fa06bc18501ad105e16f8daa88070abc7f743ff8452146a1fec2af1fe10aae39882aa82ab12340aa42078e5e081a03cc10f0a2900a6014807887f70acc20e41858e5606121f9c001023d05d6395817487d31cbc27a43178e5a0c5a1f3c1bf0929091e180824680cf0c04033420185aa08020d2c4b903490f8e1789006878b0b9c2e0870e876f1cb40b782e3075e013c25187090b72014c0d68fd4875f0b8c027870a874f168c85e427f8d6209fa1cfc43f14cd0e56196832b098d0d961778364871f1d5c1af438d81fe06721c5c72b004d0dfe17d826a86cb16ac1ac435f85de41d21a1c2e30cf61c220b5c40712e5010e8288675005900fe0b58043007e05ea19dc189025d0c56163831486733a044a0403b80760d220e6c4bb03990cce8638544865f05440988e42864b270471c89c8864339ac4a2431d938610544cf423d8dde39f426784730a4d07be11e818303dd0c56378831481b30b2c06c8036861b134446241e19d7a120a08bc1510262045c0f042fd85fa110c2228127191d0bf66cd8127088e3212168c8211d7e121a092c353024a1b8a00fcca1003d07c60f8852b03d90b1e258865305a1028e010815101450ac625e84bb142509fe0c990c71fcd09f62c182b509dd09b61c5837f17fd09ae06190e0839b10540e6425f87320c4210ac40f12f508162688e4a83e70ac424e41dd9bda3a0449c417d880e267a037c42b090201bc789416d899605220b3c40f12a9056607983f2828f102c4c641438816252a09bc4d102b1013621584d10d520a14397804d03210206242804d8902044c41d4013895e4112006c2e70cda05b2000c2e500021bc4268800d0856132407c821b051203bc25a8081064e04d41d380a50162153c789848300260d541c68cf3013a04bc10a81531d6e0a6c721830d058a38dc02684bb12e626641018936809b02b426e804d01e3200c069cded002902b620784071331013626e8805101a1f8c3ab83c51dd60b4c4a6401d85a6122a006c00109a20b94056800d118a1aec598811509da007421e86250c2e06340be84db21ce01ac2429023086605a4135401d80020034276830316621aec26888c5015a0b9439e80c5003a17fc0df850b005a149c235401d822a1544243400d815a0004172800d087a116400e4025855e3e4a00ec97d138a3fb44a040159d0224ca006c01d000200340128015028d0096000801d202e038c00684cf042a03b40bd80b101ce152c20f80ad21ce039c0a280151b2a0814190400d8002007480b841f015a)))) (q (q (ReplayFast.packedGroup 6 0x42a06ec03d00ee215c06e811f028205640d5c15512e9056640188051bda37c47d884a7054625720a0c11f13c210a417f8f7b1dbe0764346840713a9037648d803d00ee0acc055c09d12e603744bd409d81c603b41708e15099a04d405980b70a9e135203bc2b301da0b8437784cf205a05ec33883fb035644fc13482c5047214ac04e8141015644240fc80770426421a0a0c4d3203100f61c2846d007a1cf453e82af060a1bc407682e101c613b426890c909961c942fb8e15099a06b409a8163210202cc05b8141203d00f6236838501da00f415784cb02b229f2265c57321ce023409780ff099625aa236c97d09b213a423644d988da25f426c8385007a047c0d184b90932258a236c97d05e213641c2846d08e6076407f811f055e042429b89d888db25f426c8385007a047c23682f109e30764084891889df136c027c8031bda43a201ec04f007913661c2897d12521364274c18d034513660ac84d78ae6068a24ac2af02c639c21c2c49509ae052c08f82a30709135e24a814b125203b417080e3055e0a8c4be82d509ae133409a80b70226135226bc57312d606f40e144d5810604ba265ca990515052e49480ed02960abc046812f14f212fe07f8400894f29d40ca8a7a892b24a44be8495034612e47268a9e892b068c25c89aa88e712f425c89e688db12e44f24469891a3b7c4eb443b93d212344f6442993ba12344ef440781fe10a21f0ce6b13010976180825c8583101c4ef41c7924224a424684930566047c1f0891c80f71cbc10784eb05960b040e3906f00f5010e15990510d521db42fc85f701e6010c84086e0882301644bd43eb80b229a21f0d0510d521db42bd80f284bb05dc12e43db93d612344f243d993e20f2e24c8a58873f0f7c4ed4397897a12e41264385954e123476f8a4c8037006c09a436d8452083a1b0c229072d087e10f811e868730a44b54257897205542138360843f32c46b1846d1ad9086626d88031bda0bfc6838f7b120a421423883ca8427384c71d8257015105e64b4805912d9050610981790281042e33280a881ab3d4c085403388c20b841408219043e17bc019867f01a90a061658495014d09ee17185bf20da132c33d866900ba077c31e856f029109be2ba857f005909ae20789a484af095c891419b882a066a126caa51dbe293a0ebc2ef06be129c802409f8ffe0b742d5809e8327102c4c7417f836e13a40ca409f9086212c03f87a1045e3ff40eb4035823e027c01a81d3032605fc10ac4bb06fd076e4e481c1125905fe0ed82ab02fd076e013839e832725f40e9809f006a0fcc0ed837881472084051417f9fda267204fc11f006a027c1f98e15099a3e6c170817f0502074c013819304de038c15980ed026a02cc2a7812f01160e142498fed131d064e25e84b9087e2a920bfc035013e074c01382811f36215c70a84cd05c2064c07182b301da034409a84930166153c097808b087e297a0a5caa309262a3204fc14b03a6027c1f98214813f074c01a814b03b60b842668e1502fe03b409a80b30a9e093487380e3013d09360c6827a83b70d0c0ed4215887e3a046f687c306be27ca0edc43f138d068e16a85d68297074c0a5843f14f1064e21f8a6e829700d40e9814b02ff09847e4414b8686215c70a84cd05c2034452e80e301da04d4059814a81a30bec025c0c31d25009e3978026806b047c01a81d3009625ec0bf80d103d208b420f80ad0196030c631417f83a600d4025897b015603461778001018604ec6f687c306be393c4f7404b83a6080c01a81d301a20004025891b12e603760bf897e8097000415982fb0ce2012c48d897307b22602068c1d3006a00041b680ab85c619c423485c50b66064c076807905660fec09781a30dc1012e3958f72806b074c08f8001045a00d402585d30e7a09146b3404b849a02b417d910704d500d607682e1023e038c2668e15026a02cc05b854f01561cf401a828920fe0f6c1258d58806b1cf46588c7d0096047c0008035042a063433985d721ce0214771403581a20bec6ac818d07b643846a680bf006a03743b588850a0502ae000824d03b608541f08921015626921f0c4b904de385417080ed099a04d4059854f01c616ec1b88ee283b7093417d800103b60f8425c89a687c339ec16a892883b700044bd80ab1235074e004892e81f7195c1ca844c801325040e9800901f624ca0d4c48d21d503ee1f982d7097a175c24680fb127100260e9894100120acc25e81a912660bc433b81db03e61a343d3894483b71bdc39c8f9f000e273468a8a0c82af0b5c25e80de801325040e981a912660b5c25e89390012037c08f40099266251448a84650012124c159893501da055c49881152139055e232800905ae404c15d843b097a1ba483587c31bda379c3cd890507f238a2004c2f105ae12f415b8ff903b2000c0ab8d07100a06f402a85a91be2002432c82ba835324cc0ed8677040e0bc425e8331035210141f0859f126e3ebc12543e98e5e0f96355847283b724cc25e82b307ca1cbc013811f03b612342488a090936114c83341db85e2076407f8109033a076a1f2c93305e20b5c25e8331061e06a40fa840507c21f0c2cf8657126e37b46ef80ff033a43dc15986a9090e1b8474e806b07d60f9478b913087770bc473c402785660fa47b980270bda010a18fc41109b1) (q (ReplayFast.packedGroup 6 0x40cc05d892a808701dc041807b048603b40338023001600d42328043048600d4246800905f60acc04f835f011e1f0c4d28ded07d23ec44b1409f891a25d2041c07b0486019c011800b006a002403b8491091a020c0db80ed05c20bec15984650cee40cc7ad8fc920e20dac0a680a5045e1ce404e81f30d1a02ac37482dd013e1d1c38980a6815729ec76f8a3a81071234041407b815601ec121800b006a123407680670046119449080438cee3d6c103804280f702ac121800b00120bec011803503b203fc0ce807a8157090c00580350156123401189211eb624b476f89188157019c496891b06ce24aa053ca6f14ce3ea452f4083935226ac0eb897480f70bec27840678046090c0058035001219c4076817b205a115c18d80a500f6167c03384b912420d044ba4067814e12340338341010628e2033c46508d210ea011c243001600d403384910156008c0048fc9014a24a44e2817f12fa0de44c680b380a226fa033c0ab0486008c07a800b006a002403384bd05c23f24052892b01660a943bb80bb829a02744bf40b3879629da055c0231f920294841859f00160024494834112f9029e17d84db03b22014084879f12ba075448c40238046090c005803508ca063453e80678016002426d880d12fa1d5c1af89288047090c005803508ca29f41718243001600d40048023054a01dc25c806701da05ec3bb80a5029a29ac04ec35f1e5a073a033c06700ef002c06880088047008c25c89e512c61264535402385f6076426d8023021220341c7895c80470bec23283db09e1002e00580f500ee008c1598677206603f413481631eb63f243d88f9b20e2004421682c50a82010e08f80330086137425e897f12560e4c3e18ded1f6225b2021c11f100620346f687571f62010c1c989188087047c7d88179058100ce0568fa70495008e03b800b01ea0abc0118043023e25f4019809d097a0f6204ec2f109b624a41ea80ff213a1102019c97d05e2010c08f800b01ea008c17080ab04520abc03b8803100a20346f68df10eae3ec409d80bd08c2029c1b686c121e600cc16286ed0cae0aec1c989da8087002c7e480a501ea13240558229055e01dc21582892002027402183270082195c33f866b01763b0c89280ff00ba07142308033041e161401682eb0e6e18ec23181390b3e10143bd87e31be20f1c37c8a9a815701dc00580f5004602ac4be89290166047c06a84bd0795035616a82f10346137424884051532271468a8a8709361032059c4bf008502ae401880d0eae02cc1c98803016637b400580f5004601dc05590e9023d02ae15780aa816737b400580f50046246c6ef80ff0086047c7d8891880873f2426482af01ea10ac04e812f011a4492011c2e1055e010c0118776814f0a04335826880ef002c03b807b88ba059203bc00b1f9219f407a82af092a3dfc13482c5047201dc1c3910906c101de00582af1efe19f407a8269092a3f2481882c521061ff439d817100d2061c24490291d6d010e15782e1046a3e2c22c8dd901ee008201ec72f1c95002e005803d0086047c03b903b011201ec25e84b901ba215a03dc00b00ee02241598043023e00f4076822907fe01ec0538499034612344b140a792ba020e17b8edf02120d44537407b85c21cbc03d8e4b1d6e3fda03bc043001603b41708077096e04d42b9818d04520b841da85bf204a41b413d86690c460f3c26981df21fe052421b8e5708c101de0218a7d007a068c4be404380ee002c021803d20a2020c6f687c30725020e15982f101da0b846ef8083027501de1578077013a15ca03bc00b04520abc01e80a7013a02cc87389c51336161413b808d0a1a01dc1a4858a81670abc053809d04ba00f402182d500160814073814b12d6439c0de8585011a162c26e40a7807a068c021c0e3007a002c07682e112fa0acc1558857008625d44bf849312e20f444b984cd026a02dc059808b1ffd01de0b090a2808703b4021808905560acc26d88051be225fc4ae898122560bdc7bd86570d1a160c370403d807a11cc03b811f1252022448d82f1014e071c27840a785e211cc48c8edf021210ec0ec40779252022448c800b007a11cc494905101da0acc48d80d505e208a42c1902b013a017403b80bd21c604ec202877b0c7a37c42cf90bd125501de076902b0016160c11482b308e60b842308077014e04bc0da836101fe13941628ddf05161bb43bd8405048e195c6f883a5207e278a06ac2f1056603b41708ff903b2020e05e80ff025e01de114902b08c2029c02e8361043a0b140c4826480cf12e4490403d801640ec494400b807a0224005806700ee047c04180d5097a12e406ec499149d035617881a3091a023c24c8968811f34544d44083807a01dc03380890016047c0418473038e0bc40ec8109073d020e041839705e2068c246824d1a2a25a476f8aa08107020c496408981da0b8411a830101aa079a041cedf08d20e7a005c067007a01dc159800b013a437416a803b815a02ba005c067007a01dc07680430e7211cc12180e3056603b4815809d015a0bc406e90e309ba200c6f68ddf01fe01540978089011a020c01d842300423674648808f088a226400540dd83b203fc097808d0465019e01e807710ae03b406e8043023e019c48d84ef091a0fac5364067860a1bc415980ed05c208d403381e720de) (ReplayFast.packedGroup 6 0x47c01880030136271c76f899b0976025426e801521fa26fc4b58fc31281000e16a8013008243c40218edf002a011c04a8023009a000c00a82d51286175c2488fc3131d0136878800b0346027c04180d50885008e0f0893f12d2008c42140478026002c4a683451339010e00981db133d010607782d500260ba422e866f1cea05ec22f859f014a14a402083410ba23b0c2c9859700863b7c02384bb012a24fc4b4830102ee088a023c93712c2425c1c9404385aa267c02189c28063011c08f82d5002600c4026805100060182028c9ab02ae2722026c99d02ae264a018c2d50026441c0188095009a3b7c06f8963134a0ab439880570ad61aba026c2d501be26aa018d1070061010e25d80948007000c3ff401585aa0d7c00a85d68063026c26d8155152a0e4c00ac0d50f85004e009891b001600c4021801509a201ec009804d12fa210c01e80d2802b00c4021807b002a004c08f808f00a2024e4bf8971097a124426d408f8356047a021c013014e004c021803100f2017c4be40438026029c00a811f002605544ba839b12f900560188013001620146f8801500f6010c026c94912fe01cc16c84bd03f5010e08f88031bda002c0098031100a37c400a807b00e63ec44ae811d12f900564028df1100637b4018801312f606544bf897d0a620052018c0131236004c00580311302010c4bf84bd009a210c42687e702821372026c97f097a01cc89580510cae25c4800810b023d010e14b897c8063004c053897d002626044bd839b12ea12e4735402385fe1402009c013125200c4009808f125a008c049892b097a0adc26e804300a224740268491023d023e0098023011e24ac1cd8928811f004c0188023097a1374150892700a2023a011c0130016245c49082f1097202ac496802302aa137408f8929081e249c14b847f1256155448c40ab924212e400589170062137449480ab0ada24aa055c2970087103c493403185e2008e005846b1cf1004e0188043099a002c05980ef002613441e18261200241fc2158289026a3b3c15e80810e51004e059803100860bc4005811f0136004c25e8d150155004e08f80ef002601dc4e2895701d20dc4184817b12d602dc08882a9025d004e26f840501de008c0b7824b01d20cdc7d3837100260e9433385b304dd008e0118051032502ce018804305e2002c04d80b3017606344e28d1512ae269c4df83470cb6210c1898ded12d604dc19c40bb85d20ed44d389bf09720c42059ca7d023e136c0aa84df031a0ba41da826a80f70ba41da40318086002c01884bd016601ec077907f0136051c26e407b897a0d1c421884d0fce01ec26e40b385e212f468a811f008e026c055c0b3056d00c602182f105aa02ac05d877501de271c215900105e237b46f380c91f1204ec38a847b017a176483f8859138a0ce40bd81df091200c47218357016d02ee021811f05e20b541dd89c701761dd2059c0b300ed02ee6f68de7028202ec26f40ab8086026c1c987c3134e0dcc03dc141138d011e16a8a7d098e269a021c0430de201ec26886a901560a14215806f021e011a055c04300f60bc40058119015612f468a80f70aa60404178907503ea1f0c32d81dc82033fb40e940f78016255419f89a480f70bc40058119008602ac25e8d15023e055c07b810100a20bc425e8d1502ae03dc08e8105061201ec1984105828613844a3410185e2002c08c8043015612f468a811f02ae03dc077803385e20cc40fa8657006503de4d2894f06123fb44b18deb127102ae4ac80ab023e04141c981010f8603dc0c641058d521cbc2a9819104c6250a080c2d5004602ba07fc37b12d902ae03f80ef099a0e4c3e18ded0612377c4b680ff055a03943558303025e0a541498063029501fe16a8061831a037c4d440438232002c021811f00c202ac077907f2002072432b848f0dd60bc416a888d12b225b414c8231053a1f0c3e2807f07c6203c6f387ad037206ec08081050bd237341278691029d02ae0c680aa80c3010c08f81190016256c4e484bd00c226ac077907f2002072432b831312dd0186005895b05e20cfa021c1190016010c030812b00a20bc483a87c30f9237b46f387e701760d9c0c984de825704ac00589a9068a253a095c6eb05e212e40aa848d084e200c7fc8d0707f21e6a030c2f105aa256c4e484bd00b226ac028846f13210166095815480870464178805900863b7c0bc82ad00c101664e180591391046608c816082c71bec0104119852e0ba417885310e5608b408c90750d4e1f0c6f68ddf01fe017c10f416187360a5c16a8161134a378c4d54161852e12e417882d520ea02bc3e18141081e270a0acc48d0345052e05b82bf0269021e2c382b5010d052617f82fb140d04360868a9d15260474524410d830a1cc454a83b71495039608680e4800716ac42180d5000505066f68de709f9042e3758491043103f61568111025d03de0cb828481eb1aac01040dd85a60eea06acded1bce02ee27b908481570bc41c987c30f9237b46f387e70a11008615690d5060209c40104013802638ba053c91b082225fa023c4c5096a0ec4023409f929a25642418946811f102c48e408392fe11f44b6407b8816257a03bc4911319010e300822d0e7235a42f585dd127d008e20789c08017008c005800900ce0b840768043096e12f409a818d014a))) (q (q (ReplayFast.packedGroup 6 0xcc878807b1332270437482ef00ce393c1ac83df0f861d5c1dc8ded093e119c09c407ba1e20bbc0338415133a3fd41ef81f51f62123432b89611d8e264a033c33109ba200c6f68fb102720e344b6404d8066004c0e9804b84062552023c0310026074c395834b019602b420f80c318d500c60098033000600c4023901712ad011e02381c3097612f454d404783a620343ab8e4f138900c6001804d0066004c0e980310972011c101821b145d00c61f9801303a600cc1778203146a13e4018804a809b02440e180130732074a019c04d000601fc019897a80a725ec4b980f11f0901364be80030e5614f40544047a02e019a019c25f1265008e25c8155084e12340d04013800600cc10d8013004601ec08e83f305a60dec009851d12c208544984023800600cc03d821b004602b419840238066086c009802300f6270487880ba8067026c001801300f6011c397811f0066013402982d301fd011e08f80ab0006011c7e780eb00f60bc402c801300a63fd43558e811f7a24e405e81628157000c009811f008e02ac03d89c1031a02ee20782d3091603244a1405380b20b4c1bd8962808f000c03d8053008e016405d89a4808f02b4169804721ba032626e880d0eae0a64871896d017a0f9a029c0130e56133c0b986a700a502ee22a8992808f43744e0899d008e250a03dc09b0192047c05d84c90026008c00180ef04360b9403f80f9026a05ac26e80b1100637b403d851d01ea3ec44b4407b82d6000c03f807a819302ec00980230006086c4bf845512e502ee04d80130152047c059c97f00b225d2047c09b011d02a605480ab8696000a054c0d714c2029e0b5807b81e21372009c07b013e004c4be8003087a2a64169834f133501ee053801300f601844df840f00061e647e7865701b606944d340a78026029c001843d137d029e3038a9912fa0b4c2b980ae813f086c001409b8002000a04ac1bf060a026a009c003138a0b6c000811f00b2025404f80a705ca1064182899b134e115471a837b137e02c44b585f50025029e10d89a6813f0b940df83050002047c02c8a6b043638d4531845514e6026e2fa822700d102564e280030002047c02c89a70436266c10a89408027004c028407f94ca086c42b406187e6000a029c2b5216d01461138e16809b0ab41f24047882a122a01ec03d0bad00be2b8802e8087123412b40418986066a01fc2e50479004e0c08012806b0bc40a440338e6209d2014c6a30861005612180348027089c0f74005848202a2001c00312fa000c48d800300260054002816b0a190016002800312fd0016002811f006600a2017c6ad024900a60098003002a00bc25d83e112f5001600a80030052117481c8657008225d481c865700ae15ac2998dfb0b3e1cc4005803f097605542468427063e201410884511a2e374400282b51af50106052817b12ea036c2468257077e0692014c2e9002a000c01480ef0cde39d40bd845f0b3e0294193897b082a0cd47c240298026000c017802912e900be06b872b045a12ba014c155100637b440287e3091a000c00a8041001600fc25d80470b4e10541e383c907560eb4014844b13020bfc890836f0bb642143478103020e00bc68b8d110e06344a014c155100a1f8c24e8211084e123425d8451008600a2023c00312f5010e0aa88050422123421384bb089e0cb41958451100637b47d887e3082a0f241d583ad026231e409f8043147a2884156824918fd010e17f912106de176c842868f09c6040c0838504805305ec61c8127023604a45ee8c3100523102020c4bb014a05ec4ba897b01b605542468427082a069440188050cae084474182670e561e6c3758980802b000c00989728007000c00a80dd07a500f606a87748007000c009891e802b000c00589168007000c1c987c90fce0f4a001c003007a400432b8013002a0bc40fa899c807b004c4c9800b00262534009801505e20cfc4ce40158082000c1eb8013000600cc00a403b87161cac0f54033856a141a00ac2d5220e00ea001c003007a00cc0e089c4800700f425d8033002a000c16a800b023e02544ab82d506f625ac02989be8083004c4cd403d8026266c019c11f00660bc4001801500460b540058043007a047402085ab06ca34640e9829d1261010e0198003002a008c16a800b007a37ac1e8804181fe256201ec4bb05aa02540e089c08067047c1788003002a008c16a801300660c3c3e18ded1f6200f408e8960807b0b54178830f0f8a37c400583af036e25344ce824503a100ce1788003002a008c07784390e22004c00580330e5e00f427584a90d1a3b7432b81f5145a09e4086403380662672011c2e907790056011801514fa12ec0d14031891a2a7a011c01500262a5c00984d7091a2a4200ac003002a047c25d80310046056449c913300fd008e00580410046010c3978deb09d61a3413c83d1149d010e25d82d5012a2692020c4bb05e20b5402081d322663a142468a32808312ec16a809500820f44519404185e212340ab81d9146e04246f58a1c806312ec06b802306fe24e2011c4bb02b10056001811f05e2004c005801521ba008c0ac8a931a2a2a3c0188fed141d00c63978deb09d60dd45234023945a055c515401585e20b5400980150612441c73d8e85015a123418b8a46802b0b540058a2b0972037a001c2d50026) (ReplayFast.packedGroup 6 0xc44b14033831a25644a7803185ae037a011c94901323b7c4ae401d80360024001801500c2004c4ad89c9202e026425e896f021205f4145401b8012000c00a8013092e07a40f1895512b600c44a64015803a0054011801a8043000c1728e35016203e4077809f099200240df830101ca00840a9868d01fa448482e8085044e0d32011c34500c2000c00490a70105007600d80150006018401180b28037005412180610012000c0df82e50026272416d80591356132404f80ef1c6a260401980b106f6089c4b7830101ca054c82e80fc802b090c004800305ca125c26781e3002a006c00e866f01de38d407c8e7508be02c476e825918ee10bc0438152803b000c00481e3220e005416980ad2239006e001800903c6125c4b9803112f500560098981063a0d8c4cf400b802a007403080090006002c00d809f12fa266c4ab89c51dbe0b5c1e6896b137e089c161401b80261cdc03080031196063426d88031782006a00ec015001625f41a289c4802b005437780090026000c03081e30016006c401801d07de255a00ec8cb220e136a00dc0091bce0d0c3f78956802b018400a800b05d200240098003013e38d40c1855d014a199c00d805d214a3b7c4b5401b80261cec73e89bf1336167c20e401580c2002c00a8243134e05544018de705d2133c0048003078a03140df820b1d760d0c0af847700590056009873b0016018474182431d76269c0aa88031bce000c00481bf007e0c041a140098012005400d809f0562000c1728941099203bc09a80b107e6004c4a28edf12620ab4072815101fa022c031893503ee1244436401b80c2000c00a80090436006c878801d1dbe008c01a82d305ae009201ac2fb007900964b68f5b12b1008e76f82e51c6a02c4077895d055a03940a880fd0116018c04981f7100500760098215133d006e1728e35016203bc878800b1dbe25f44e2896b05ae02bc07285d721fa054406a808b02221f0c14d812e80130054004845d128210fc00a800908ba002a00ac003002a006c00e83f3087e008a00ec01313562724001801307e6405c02c895a8037026c08f801b003a008e0e9893900b2250a00ec09b023e0bfc0c6801d12ea26a416b803c803b000c172809b023e3b7c17f86eb031a0554213848d100a1f4c74981d9226e341c1088df1012e164402a81030d2a1a3c00e80ed004a0f7c4ce888d004625b2012c97312ba219c011c0fb03cd00760c6807307be175c16989588037026c08f818d002626ac4a289c9000601640aa848d05f60b944ad880503b203b46f8810912de079c2298980802b005400485bf052e115c32b800307e63f3c06d8023134d005604d811f099e0024001829f078a195c0058013006a026c8838a7d1d2607647bd8d071282266c4d3888500aa040c34a868f0bca02fc00e400b8026271a004c0410036002400a800b004a010c7d689a48087004c0058155100620344df8de70eae16bc1928e4f12f5009600a801313863b7c4b48235054a21fc00482fb00160b7c4cc84bb004a0b3c4d28155091a109c402880d226e062c74981d904221d5c34786950bca030405f8103072a014c226844f1c9e195c06d819f1381010600d8009002a002c02080431dbe073471c885b0fce3eb4005804705be43c44b08f0f0385011e0cc84f912c1010e02080150016004c02189c91f5a004c4cf83cd05ae014a021c00b0026066427c896f133e0c740848382808300540048041039a38e442d87e702aa264c02189a9054225d2020c009002a004c4d58155101a1d5c02080431392393c4c040438016004c1d3404180260054246899f0086272402080528087004c00a84b900120bec24681d9021225bc11a82a500160b7c00980ed099e1bb43bb905b02d9006e00d8043127e011c25c809f1271011e0098320808710fc00d80131386004c001825f0972086c4d5401d872a010a00dc01b003a074c49f8455126d007600e801a8067004c4cf895b08aa270a00ec09b023e009425e86f70026014c39c82d7003a012c1ee837b015e3e0c4b4834d05760ab47ef401b8026006c4a2893f126e00c625d8e6a8037006c0128053002600c44cf894d0a4a2662018c00305ce026c08f84bb003a073476f895505a6037c05789a5069a39d433785b512d2171c02d8290803b004c4ad831d0039009600989c7137e07344cd401b802627244e081cd1339004e019800b05be00c43788013060a17d412d85bd037e089c02885b100d2031c2ad855704aa006a009c0330016405c0278047009a12f400981d305de00cc00583f30062009410380d1091a08544c9402580160fcc4b5810903b2009403b404f806200cc152801303a60fa410a899a809b004c0e9804705de00cc00583f3006201340279037040e43c44b681a91351013e4e28033001600041f9803102ea12c40488a7d21d625aa026c03300620a3410a899c808f00cc00590170066002c1f98031008e25f4103804f011d011e019800b00620a3403f80a6806700cc02680030062089c2fa8e31017a147402383f300260ae417280951c6a437423a8ff880cf0b940a88e0a809b000c019801303a6011c7f68958808f10f4018c04700161bc401883051bfe15840054047808e00cc009816706622562023c03101ae004c4ab403380262522018c003009a405c02682df008e0fcc018801303a6)) (q (ReplayFast.packedGroup 6 0x26ec1788003124a34544db8011000e047c2a99105137900160008007023e004400180e7001a25e44c489a3002640e428386d9025a106c0024013800226244cb8329124a001c08f8423007626dc4de84130b4e0fdc6ce8d991b2a1f1c381882905fa0fc4002400d800e047c008800d011a107c70d400d8e6200bc02b400b853a00ca002c23b04da00141c0837d1b3d00161c491128007001c08f801100061aa40d380148007000400880030016001c08f80050026005c4de90a70019005e0df82e5000e047c182851d0eda395c75b8e3f0bee396c10b806703e20a1c2e684cd0629004e0088003001602f414f80d703c600044bc89bd132e26dc17884088017032c001400582261662001c00300160014003811f0022072400640038016001c08f801105ca13443548013002e000c09181210236043c7e781511c6a04d425184a5090200dc00d80810ed9006e410815d00922fbc0d84017800a001c08f801100261aa4268806f022612142128653083200044a9893d12f226ec4b389a30dd20a74118865b1d021dec3c187ad1eee094418c899680271aa42688115050e3d840388002801700140088007023e002c00980158d620036000895312f226f44b3800d05a6404c10d80148027002c0028007023e004c08a811b1f9e0032009c007023e408c005800505ca3a74035801b026a3f3c08b800d8002001c08f895312f226ec4de8967132e0b4c80984c3002a400c81f400b8016001c08f801105ca094c26886a92046000c08a8123021e0bd2005c007023e004c08a801102460b94002800b002e0c1c011811b021e054409a84a10019004e003811f05ca0044002800b002e008435886ad0d460c1c0148581005600c4016801305ca38d430284f3056a007a018c2e501d6038400d84b3066500ae003811f00221ac418380230b021a8c35680b502620cbc06c82cd0056004c016c6d1213900ae09880b9016a04cc003811f002216043568605064613cc1ae802b005a4004366909c805b0d24860801e8057160417286c90c4a0ddc800839c8053000439c8601127a00ac4db402385ca128c2198169058d0086003811f05ca0044002800b002e000c2438e9d00d612a41a9801b1f9e04d405a8117065e054406c82d1047e008403680230b3a09f401640158002254c00a89ba8047001c08f8011090e0d4c172806b026a02d47e7860509e6008c14483910411008e2c083490d12404436e812d06ee0e92010c601083e008200dc0eb01c200da00bc01720460d5404286b1060e09fc15a8587095a0e8c1d080cf0a5a3e7a005c005000e047c00882e509a21aa4811800b0006048c08d810f02a204d4251800d894a028c01b815d051d000e2428e9d00d610cc001400b8d520c34164829108fe063a002c007023e00440a281a707ae017c2438e9d003601140e48023037e001441d885909120cbc2b14005899e003400b835700e201940b980050912002c0f24005899e05cc006829f0dde0b94709854d000a1b5c36a820d0365008e14f84210c020884010c001127a265c1ad89b68037001c08f8011028a069c74e848700be133c00683d7053e0d4c0b9801b0daa002c30081e301ce107c7e0401b828a069c24383532046133c006854d005210d416581510766054a005c6610e063ecc01640078002001c00580110112259c084897900361004492401b8002001c0768fcf00160084008808912f2265c4b382d70986008c4de801b004b195c1fe40238002001c005897905e200440448967021200840768fcf132e008c09e80bd0566402c18280cd1c6d008e000877b0f0237c442d8369136e147461489bc80430074003800b0022022437b80228033130468a40078002254c0038009004200044b382db06f5001e008800b000e006415c8030803300440048007004200040058deb05b61ba44cb89bd0986006449285ab0ffe0f04421884b1bda379c3f28dcd07521e6c72f842508e2268c89c84c901de0fd4223845a8033002c18082e5037e142c012400780220024010803500020ab400586f7136e00f4492803f0cae196c4d180ef1f4e117c00c8989067a12a421680070e7203cc255403f8b4a3a6c273884e807b0004178821b0073452c4d1403580120084000800b136e265c1b48843109e38943ab822507262492019c2db03960c2a018c4cd055a08a41ff8f8b02ee160c77480b7035e00e403a8c370df602841f64025a14a05dc13e805c804300840048025000211f44b34025804200241698011217e002a010c001002226ec005800101ae26f2005c001001624f200dd0490df9002e000800b0022008400d802312ce0094492800112f21ba47d8878101860802012c00112f2405c4cb8001056603b41708fb10ef637c41b489b702b6105c1158583089207b464c81508047000400e902d12ce3b7c4de40218022002c00d82e101da3d6c0f3831b0cae0074000897913460b5c2608272803b00044dd401b8002254a00acdbf1345004e1158518802300044dc400b8016003e000893c8017002417782d31fd5002600089788007054c00780368003002c00e80090006018400a802305e6006c0df82e50002004c76f8031013e38d407c802521e20a840108969128e089c159867703fe0b3c0089011058a08e4817807c8063018400e8edf0012000c00a802300360634019809912da) (ReplayFast.packedGroup 4 0x22001400082a705c2001c076801b0eed00060038001000a00440118003004200740048027002e007c00880050006009c00b80ed004200747cd80130982002400080231f9e3454006400380220064006800b0006005c010801d00120b5c0008005000e038c1598f9b0026404c23c84c10dfa005432b84cd1ce23e540a680a5016e02741ff800e8033002c010801d00120b5c000800501da3f3c00a84c32026009437e400380120064010801d05ae00140768fcf002a3844001800e8033002400082f9004200740088005000e00347cd80190025008600280210052002c004801103d239340064029800a40b40084007800e047a011c2ed0011008600b80110e6207f4002401f8506005200dc2b3022a0cec14340018002259a00bc001136d00560008996802700044d1400d80022492005c0011379000e0018403046e1582002c00100220014006897900020bc44dd8003124a254c003811f002603bc800907f0cae07240058966802700044dd82f10072254a006c001000a001c08f8011052e01e402f895312f226dc4de82d31bc5001600080110006001c08f800520020f5c32b89251376265c261800c800b0004002800312a624944dd89a3132e130432d800d8e02210c6f6800d1d0224f2006c00112f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27030 : (runProg 6 (evenMask 217) (s27030,get4 s27030 0) p27030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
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
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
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
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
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
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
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
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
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
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h15 h24 h39 h60 h64 h76 h78 h80 h84 h103 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u72 := (R u80 (R u78 (R u76 Z814 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s27030 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1169 u24 24),Z5530,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R u39 Z2001 39) u47 47),(R Z6841 u108 108),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,(R Z2837 u103 103)⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),(R (R Z4034 u8 8) u72 72),(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1383,(R Z5776 u60 60),Z1383,Z1383⟩,⟨(R Z2236 u108 108),(R Z7247 u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z2993⟩,⟨⟨(R u15 Z524 15),(R (R Z4700 u60 60) u112 112),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u93 Z1590 93),(R Z6208 u108 108),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),(R Z7539 u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3183⟩,⟨⟨Z979,(R (R (R Z4858 u8 8) u72 72) u96 96),Z979,Z979⟩,⟨Z1833,(R Z6531 u64 64),Z1833,Z1833⟩,⟨Z2671,(R Z7729 u64 64),Z2671,Z2671⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3800,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1199,(R Z5607 u96 96),Z1199,Z1199⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),(R Z6866 u108 108),(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,Z2873⟩,⟨⟨(R u65 Z233 65),Z4429,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),Z5849,(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2313 109),Z7312,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3026⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4806 u8 8) u72 72),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6284,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2550 113),(R Z7576 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3258⟩,⟨⟨(R u84 Z1030 84),(R (R Z4883 u8 8) u72 72),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1868 u108 108),Z6584,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2743,(R Z7750 u108 108),Z2743,Z2743⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1304,(R Z5669 u60 60),Z1304,Z1304⟩,⟨Z2147,(R Z6985 u108 108),Z2147,Z2147⟩,Z2892⟩,⟨⟨(R u15 Z317 15),(R (R Z4543 u60 60) u96 96),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u93 Z1486 93),(R Z6004 u108 108),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2335 45),(R (R Z7382 u64 64) u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3048⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4823 u8 8) u60 60) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1759,(R Z6404 u24 24),Z1759,Z1759⟩,⟨(R u49 Z2589 49),(R Z7641 u24 24),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3318⟩,⟨⟨(R u93 Z1076 93),(R (R Z4899 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1943,(R (R Z6652 u64 64) u108 108),Z1943,Z1943⟩,⟨Z2775,(R Z7793 u64 64),Z2775,Z2775⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3994 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1350,(R Z5718 u96 96),Z1350,Z1350⟩,⟨Z2187,Z7093,Z2187,Z2187⟩,Z2973⟩,⟨⟨(R u78 (R u76 Z486 76) 78),(R Z4656 u112 112),(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z6115,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u49 Z2490 49),Z7514,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u84 Z923 84),(R (R Z4840 u8 8) u72 72),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1817 u103 103),(R (R Z6468 u24 24) u108 108),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z7671 u24 24) u108 108),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,Z3357⟩,⟨⟨Z1133,(R Z5463 u96 96),Z1133,Z1133⟩,⟨Z1968,(R Z6747 u64 64),Z1968,Z1968⟩,(R u39 Z2797 39),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3762,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1180,Z5544,Z1180,Z1180⟩,⟨(R u39 Z2033 39),(R Z6849 u108 108),(R u39 Z2033 39),(R u39 Z2033 39)⟩,Z2841⟩,⟨⟨(R u84 (R u76 Z181 76) 84),(R (R (R Z4039 u8 8) u60 60) u72 72),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1401,Z5784,Z1401,Z1401⟩,⟨(R Z2240 u108 108),(R Z7256 u64 64),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z2997⟩,⟨⟨(R u15 Z531 15),Z4715,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1627 u16 16) u24 24),Z6228,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2522,Z7543,Z2522,Z2522⟩,Z3206⟩,⟨⟨(R u84 Z1018 84),(R (R (R Z4863 u8 8) u72 72) u112 112),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1837,Z6539,Z1837,Z1837⟩,⟨Z2675,Z7735,Z2675,Z2675⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3829,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1234 84),Z5616,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u45 Z2095 45),Z6876,(R u45 Z2095 45),(R u45 Z2095 45)⟩,Z2877⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z4458 u60 60),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u84 (R u76 Z1447 76) 84),Z5956,(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u109 Z2318 109),Z7323,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3031⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R (R Z4810 u8 8) u60 60) u72 72),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1723,(R Z6356 u24 24),Z1723,Z1723⟩,⟨(R u113 Z2554 113),(R Z7590 u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3263⟩,⟨⟨(R u84 Z1034 84),(R (R Z4887 u8 8) u72 72),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6600 u64 64),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2752,(R Z7758 u64 64),Z2752,Z2752⟩,Z3542⟩⟩,⟨⟨⟨Z87,Z3876,Z87,Z87⟩,⟨Z1322,Z5678,Z1322,Z1322⟩,⟨Z2153,Z7029,Z2153,Z2153⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4564,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1492 93),Z6020,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7492,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3079⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4827 u8 8) u72 72) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1763,Z6420,Z1763,Z1763⟩,⟨(R u113 Z2603 113),(R (R Z7645 u24 24) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3324⟩,⟨⟨Z1095,(R (R Z4903 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1948,Z6668,Z1948,Z1948⟩,⟨Z2779,(R (R Z7802 u64 64) u108 108),Z2779,Z2779⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4006 u8 8) u72 72) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1356,(R Z5734 u96 96),Z1356,Z1356⟩,⟨Z2197,Z7148,Z2197,Z2197⟩,Z2979⟩,⟨⟨(R u78 Z492 78),(R Z4664 u60 60),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z6128,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u49 Z2496 49),Z7522,(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z928,(R (R Z4845 u8 8) u72 72),Z928,Z928⟩,⟨Z1821,(R Z6484 u24 24),Z1821,Z1821⟩,⟨(R (R Z2654 u20 20) u60 60),(R (R Z7684 u24 24) u64 64),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,Z3410⟩,⟨⟨Z1140,Z5493,Z1140,Z1140⟩,⟨Z1973,(R Z6778 u64 64),Z1973,Z1973⟩,(R u39 Z2804 39),Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3767,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1186,Z5555,Z1186,Z1186⟩,⟨Z2041,Z6854,Z2041,Z2041⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨(R u1 Z195 1),(R (R Z4043 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1408,(R Z5799 u60 60),Z1408,Z1408⟩,⟨Z2247,(R Z7271 u64 64),Z2247,Z2247⟩,Z3012⟩,⟨⟨(R u76 Z546 76),(R Z4728 u60 60),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z6248 u24 24),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2526 49),(R Z7547 u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3211⟩,⟨⟨(R u84 Z1022 84),(R (R Z4867 u8 8) u72 72),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1848,Z6552,Z1848,Z1848⟩,⟨(R u49 Z2693 49),Z7739,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3847,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1255 29),(R Z5635 u60 60),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2121 109),(R Z6925 u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2882⟩,⟨⟨(R u78 Z281 78),Z4488,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u84 Z1454 84),Z5976,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2323 109),(R (R Z7342 u24 24) u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3035⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R Z4814 u8 8) u72 72),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1735,Z6372,Z1735,Z1735⟩,⟨(R u113 Z2558 113),(R Z7605 u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3301⟩,⟨⟨(R u84 Z1039 84),(R (R (R Z4891 u8 8) u60 60) u72 72),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u109 Z1906 109),Z6616,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2764,Z7770,Z2764,Z2764⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1330,Z5694,Z1330,Z1330⟩,⟨Z2159,Z7082,Z2159,Z2159⟩,(R u113 Z2934 113)⟩,⟨⟨(R u1 Z408 1),Z4582,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z6052,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2420 109),Z7499,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3085⟩,⟨⟨Z901,(R (R Z4832 u8 8) u72 72),Z901,Z901⟩,⟨Z1789,Z6436,Z1789,Z1789⟩,⟨(R u113 Z2613 113),(R (R Z7653 u24 24) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3328⟩,⟨⟨(R Z1117 u24 24),Z5429,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1956,(R Z6688 u64 64),Z1956,Z1956⟩,⟨Z2783,(R (R Z7822 u64 64) u108 108),Z2783,Z2783⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4012 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1360,(R Z5741 u96 96),Z1360,Z1360⟩,⟨Z2205,Z7202,Z2205,Z2205⟩,Z2985⟩,⟨⟨(R u76 Z499 76),Z4680,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z6172,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2506 113),(R Z7530 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z958 u20 20),(R (R (R Z4849 u8 8) u72 72) u96 96),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1825,Z6500,Z1825,Z1825⟩,⟨Z2662,(R Z7690 u108 108),Z2662,Z2662⟩,Z3418⟩,⟨⟨Z1145,(R Z5506 u60 60),Z1145,Z1145⟩,⟨(R u39 Z1983 39),(R Z6805 u64 64),(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z2818,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3793,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1195,Z5592,Z1195,Z1195⟩,⟨Z2068,(R Z6862 u64 64),Z2068,Z2068⟩,Z2869⟩,⟨⟨(R u65 Z221 65),Z4341,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1412,(R Z5811 u60 60),Z1412,Z1412⟩,⟨(R (R Z2267 u12 12) u60 60),Z7307,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,Z3018⟩,⟨⟨(R Z564 u79 79),(R (R Z4801 u8 8) u72 72),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6268 u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2530 49),Z7555,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3242⟩,⟨⟨(R u84 Z1026 84),(R (R Z4872 u8 8) u72 72),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1857,(R Z6568 u64 64),Z1857,Z1857⟩,⟨(R u113 Z2719 113),Z7743,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3855,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1287 93),(R Z5656 u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2136,(R Z6952 u108 108),Z2136,Z2136⟩,Z2887⟩,⟨⟨(R u78 Z293 78),(R Z4504 u60 60),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u29 Z1470 29),Z5992,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2330 45),(R Z7363 u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3043⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R Z4819 u8 8) u72 72),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨Z1750,Z6388,Z1750,Z1750⟩,⟨(R u49 Z2578 49),(R Z7631 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R u29 Z1050 29),(R (R (R (R Z4895 u8 8) u60 60) u72 72) u112 112),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1927,(R Z6636 u108 108),Z1927,Z1927⟩,⟨Z2771,(R Z7780 u108 108),Z2771,Z2771⟩,Z3586⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3884,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1343,(R Z5705 u60 60),Z1343,Z1343⟩,⟨(R Z2183 u108 108),Z7086,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z2952⟩,⟨⟨(R Z455 u77 77),(R Z4603 u112 112),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1505 29),Z6092,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z7505 u24 24) u108 108),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3093⟩,⟨⟨(R Z907 u20 20),(R (R Z4836 u8 8) u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1812 u103 103),(R Z6452 u24 24),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2617 113),(R (R Z7666 u24 24) u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3351⟩,⟨⟨(R Z1121 u24 24),(R Z5451 u60 60),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1962,(R Z6708 u64 64),Z1962,Z1962⟩,⟨Z2787,Z7844,Z2787,Z2787⟩,Z3642⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R (R Z4030 u8 8) u72 72) u112 112),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1369,(R (R Z5751 u60 60) u96 96),Z1369,Z1369⟩,⟨Z2232,(R Z7208 u108 108),Z2232,Z2232⟩,Z2989⟩,⟨⟨(R u78 Z503 78),Z4688,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u29 Z1566 29),Z6192,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2511 113),Z7534,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u84 Z968 84),(R (R (R (R Z4854 u8 8) u72 72) u96 96) u112 112),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1829,Z6516,Z1829,Z1829⟩,⟨(R u84 Z2667 84),(R Z7711 u64 64),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3460⟩,⟨⟨Z1161,Z5525,Z1161,Z1161⟩,⟨(R u39 Z1993 39),Z6830,(R u39 Z1993 39),(R u39 Z1993 39)⟩,Z2831,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3758,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1172 u24 24),Z5531,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R u39 Z2003 39) u47 47),Z6842,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,(R Z2838 u103 103)⟩,⟨⟨(R u84 (R u76 Z175 76) 84),(R (R Z4035 u8 8) u72 72),(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1386,Z5777,Z1386,Z1386⟩,⟨(R Z2237 u108 108),Z7248,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z2994⟩,⟨⟨(R u15 Z525 15),(R Z4704 u112 112),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u93 Z1592 93),Z6212,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2516 113),Z7540,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3195⟩,⟨⟨Z980,(R (R Z4859 u8 8) u72 72),Z980,Z980⟩,⟨Z1834,(R Z6532 u64 64),Z1834,Z1834⟩,⟨(R u84 Z2672 84),(R Z7731 u64 64),(R u84 Z2672 84),(R u84 Z2672 84)⟩,Z3467⟩⟩,⟨⟨⟨Z35,Z3823,Z35,Z35⟩,⟨Z1200,Z5611,Z1200,Z1200⟩,⟨(R (R Z2082 u72 72) u112 112),(R Z6867 u108 108),(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,Z2874⟩,⟨⟨(R Z244 u77 77),Z4430,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u84 Z1441 84),(R Z5851 u60 60),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2314 109),Z7314,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3028⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z4807 u8 8) u72 72),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6288,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),(R (R Z7577 u24 24) u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3259⟩,⟨⟨(R u84 Z1031 84),(R (R (R Z4884 u8 8) u72 72) u112 112),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1869 u108 108),Z6588,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2748,(R Z7751 u108 108),Z2748,Z2748⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3873,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1307,Z5670,Z1307,Z1307⟩,⟨Z2150,(R Z6991 u64 64),Z2150,Z2150⟩,Z2893⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R Z4547 u96 96),(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨(R u93 Z1488 93),Z6008,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2337 45),Z7390,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3049⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4824 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1760,Z6408,Z1760,Z1760⟩,⟨(R u49 Z2590 49),(R (R Z7642 u24 24) u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3319⟩,⟨⟨(R u93 Z1077 93),(R (R Z4900 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1945,Z6656,Z1945,Z1945⟩,⟨Z2776,(R Z7795 u64 64),Z2776,Z2776⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3998 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1353,(R (R Z5722 u60 60) u96 96),Z1353,Z1353⟩,⟨(R Z2188 u108 108),(R Z7110 u24 24),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z2975⟩,⟨⟨(R u76 Z488 76),Z4659,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1533 93),Z6116,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2492 49),(R Z7515 u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R Z3103 u108 108)⟩,⟨⟨(R u84 Z924 84),(R (R Z4842 u8 8) u72 72),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1818,(R Z6472 u24 24),Z1818,Z1818⟩,⟨(R Z2651 u20 20),(R (R (R Z7672 u24 24) u64 64) u108 108),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3359⟩,⟨⟨Z1134,Z5471,Z1134,Z1134⟩,⟨Z1969,(R Z6763 u64 64),Z1969,Z1969⟩,(R u39 Z2801 39),Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1181,Z5545,Z1181,Z1181⟩,⟨(R u39 Z2035 39),Z6850,(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z2843⟩,⟨⟨(R u76 Z182 76),(R (R (R Z4040 u8 8) u60 60) u72 72),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1404,(R Z5786 u60 60),Z1404,Z1404⟩,⟨Z2241,(R Z7258 u108 108),Z2241,Z2241⟩,Z2998⟩,⟨⟨(R Z536 u12 12),Z4719,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z6232 u64 64),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2523 49),Z7544,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3207⟩,⟨⟨(R u84 Z1019 84),(R (R Z4864 u8 8) u72 72),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1838,Z6540,Z1838,Z1838⟩,⟨Z2681,Z7736,Z2681,Z2681⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1240 84),Z5618,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u109 Z2110 109),(R Z6877 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2878⟩,⟨⟨(R Z270 u8 8),(R Z4459 u60 60),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u84 Z1448 84),Z5960,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u109 Z2319 109),(R Z7332 u24 24),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3032⟩,⟨⟨(R u76 Z605 76),(R (R Z4811 u8 8) u72 72),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1729,Z6360,Z1729,Z1729⟩,⟨(R u113 Z2555 113),(R Z7596 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3291⟩,⟨⟨(R u84 Z1035 84),(R (R Z4888 u8 8) u72 72),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u45 Z1879 45),(R Z6604 u108 108),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2754,Z7761,Z2754,Z2754⟩,Z3543⟩⟩,⟨⟨⟨Z88,Z3877,Z88,Z88⟩,⟨Z1323,Z5679,Z1323,Z1323⟩,⟨Z2156,(R Z7035 u64 64),Z2156,Z2156⟩,(R u113 Z2927 113)⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4565,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1493 93),Z6024,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2363 109),Z7493,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3080⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4828 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1765,(R Z6424 u108 108),Z1765,Z1765⟩,⟨(R u113 Z2604 113),(R Z7646 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3325⟩,⟨⟨Z1102,Z5419,Z1102,Z1102⟩,⟨Z1950,(R Z6672 u64 64),Z1950,Z1950⟩,⟨Z2780,(R Z7807 u64 64),Z2780,Z2780⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4007 u8 8) u72 72) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1357,(R (R Z5735 u60 60) u96 96),Z1357,Z1357⟩,⟨Z2198,(R Z7151 u64 64),Z2198,Z2198⟩,Z2982⟩,⟨⟨(R u78 (R u76 Z496 76) 78),Z4667,(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨Z1553,Z6132,Z1553,Z1553⟩,⟨(R u49 Z2497 49),Z7523,(R u49 Z2497 49),(R u49 Z2497 49)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z934,(R (R (R Z4846 u8 8) u60 60) u72 72),Z934,Z934⟩,⟨Z1822,(R Z6488 u24 24),Z1822,Z1822⟩,⟨Z2659,(R (R Z7686 u24 24) u64 64),Z2659,Z2659⟩,Z3412⟩,⟨⟨Z1141,(R Z5496 u60 60),Z1141,Z1141⟩,⟨Z1974,Z6796,Z1974,Z1974⟩,(R u39 Z2807 39),Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3769,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1187,Z5557,Z1187,Z1187⟩,⟨Z2042,(R Z6855 u64 64),Z2042,Z2042⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R u1 Z201 1),(R (R Z4046 u8 8) u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1409,Z5800,Z1409,Z1409⟩,⟨Z2253,(R (R Z7277 u64 64) u108 108),Z2253,Z2253⟩,Z3015⟩,⟨⟨(R u76 Z547 76),Z4731,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6252,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2527 49),(R Z7549 u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u84 Z1023 84),(R (R Z4869 u8 8) u72 72),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1850,Z6556,Z1850,Z1850⟩,⟨(R u113 Z2708 113),(R Z7740 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3850,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1267 29),Z5636,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2122 109),(R Z6931 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2883⟩,⟨⟨(R u78 Z282 78),Z4492,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u76 Z1455 76),Z5980,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2325 109),(R Z7352 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3037⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R (R Z4815 u8 8) u72 72) u96 96),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1736,(R Z6376 u108 108),Z1736,Z1736⟩,⟨Z2575,(R Z7611 u64 64),Z2575,Z2575⟩,(R Z3311 u112 112)⟩,⟨⟨(R u84 Z1040 84),(R (R Z4892 u8 8) u72 72),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u109 Z1917 109),Z6620,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2768,(R Z7775 u64 64),Z2768,Z2768⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1337,(R Z5695 u60 60),Z1337,Z1337⟩,⟨Z2171,(R Z7083 u24 24),Z2171,Z2171⟩,(R u113 Z2939 113)⟩,⟨⟨(R Z429 u13 13),Z4588,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u29 Z1501 29),Z6060,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),(R Z7500 u64 64),(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,Z3087⟩,⟨⟨(R Z904 u20 20),(R (R (R Z4833 u8 8) u72 72) u112 112),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1799,Z6440,Z1799,Z1799⟩,⟨(R u113 Z2614 113),(R Z7654 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3331⟩,⟨⟨(R Z1118 u24 24),Z5433,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1957,Z6696,Z1957,Z1957⟩,⟨Z2784,(R Z7825 u108 108),Z2784,Z2784⟩,Z3637⟩⟩,⟨⟨⟨Z139,(R (R Z4015 u8 8) u72 72),Z139,Z139⟩,⟨Z1362,(R (R Z5747 u60 60) u96 96),Z1362,Z1362⟩,⟨Z2209,Z7204,Z2209,Z2209⟩,Z2986⟩,⟨⟨(R u76 Z500 76),(R Z4683 u60 60),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1557 29),Z6180,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2507 113),Z7531,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z959 u20 20),(R (R (R Z4850 u8 8) u72 72) u96 96),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1826,Z6504,Z1826,Z1826⟩,⟨(R u84 Z2663 84),(R Z7696 u64 64),(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3422⟩,⟨⟨Z1146,(R Z5507 u60 60),Z1146,Z1146⟩,⟨(R u39 Z1984 39),Z6809,(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z2820,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3794,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1196,(R Z5595 u60 60),Z1196,Z1196⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),(R Z6863 u108 108),(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,Z2870⟩,⟨⟨(R u65 Z226 65),Z4374,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1413,(R Z5814 u60 60),Z1413,Z1413⟩,⟨(R (R Z2268 u12 12) u60 60),Z7309,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,(R Z3020 u60 60)⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R (R Z4802 u8 8) u72 72) u96 96),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6272,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2531 49),Z7559,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3244⟩,⟨⟨(R u84 Z1027 84),(R (R (R Z4873 u8 8) u60 60) u72 72),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1860,Z6572,Z1860,Z1860⟩,⟨(R u113 Z2720 113),Z7745,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3857,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1292 93),(R Z5661 u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2139,(R Z6958 u64 64),Z2139,Z2139⟩,Z2888⟩,⟨⟨(R Z296 u72 72),(R Z4519 u96 96),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5996,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2331 45),(R Z7369 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3044⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R Z4820 u8 8) u72 72),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨Z1751,Z6392,Z1751,Z1751⟩,⟨(R u49 Z2579 49),(R Z7633 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨(R u29 Z1051 29),(R (R (R Z4896 u8 8) u72 72) u112 112),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1931,(R Z6640 u108 108),Z1931,Z1931⟩,⟨Z2772,(R (R Z7781 u64 64) u108 108),Z2772,Z2772⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3885,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1347,(R Z5706 u60 60),Z1347,Z1347⟩,⟨(R Z2184 u108 108),Z7087,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z2965⟩,⟨⟨Z459,(R Z4604 u112 112),Z459,Z459⟩,⟨(R u29 Z1507 29),(R Z6100 u64 64),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z7511 u24 24) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3096⟩,⟨⟨(R u84 Z920 84),(R (R Z4837 u8 8) u72 72),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1813 u103 103),(R Z6456 u24 24),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2626,(R (R Z7667 u24 24) u108 108),Z2626,Z2626⟩,Z3352⟩,⟨⟨Z1127,Z5452,Z1127,Z1127⟩,⟨Z1963,(R Z6712 u64 64),Z1963,Z1963⟩,⟨Z2792,Z7846,Z2792,Z2792⟩,Z3644⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R (R Z4031 u8 8) u72 72) u112 112),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1370,(R Z5752 u96 96),Z1370,Z1370⟩,⟨Z2233,(R (R Z7231 u24 24) u108 108),Z2233,Z2233⟩,Z2990⟩,⟨⟨(R u78 Z504 78),Z4692,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z6196,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2512 113),Z7535,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u84 Z969 84),(R (R (R Z4855 u8 8) u72 72) u96 96),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1830,Z6520,Z1830,Z1830⟩,⟨Z2668,(R (R Z7717 u64 64) u108 108),Z2668,Z2668⟩,Z3462⟩,⟨⟨Z1164,Z5526,Z1164,Z1164⟩,⟨(R u39 Z1996 39),(R Z6838 u64 64),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R Z2834 u103 103),Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3759,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1175,(R Z5540 u96 96),Z1175,Z1175⟩,⟨Z2030,(R Z6847 u64 64),Z2030,Z2030⟩,(R Z2839 u103 103)⟩,⟨⟨(R u76 Z176 76),(R (R (R Z4037 u8 8) u60 60) u72 72),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1395,Z5778,Z1395,Z1395⟩,⟨(R Z2238 u108 108),Z7249,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z2995⟩,⟨⟨(R u15 Z529 15),(R Z4708 u112 112),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u93 Z1594 93),Z6220,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2518 113),Z7541,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3200⟩,⟨⟨Z988,(R (R Z4861 u8 8) u72 72),Z988,Z988⟩,⟨Z1835,Z6535,Z1835,Z1835⟩,⟨(R u84 Z2673 84),Z7733,(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3826,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1228 84),(R Z5614 u60 60),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2083,(R (R Z6868 u64 64) u108 108),Z2083,Z2083⟩,Z2875⟩,⟨⟨Z247,(R Z4452 u112 112),Z247,Z247⟩,⟨(R u76 Z1442 76),Z5852,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2315 109),Z7318,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3029⟩,⟨⟨(R u76 Z599 76),(R (R (R Z4808 u8 8) u72 72) u112 112),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6292 u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),(R Z7587 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3260⟩,⟨⟨(R u84 Z1032 84),(R (R Z4885 u8 8) u72 72),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1870 u108 108),Z6592,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2749,(R Z7752 u108 108),Z2749,Z2749⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1316,Z5671,Z1316,Z1316⟩,⟨Z2151,(R Z7008 u64 64),Z2151,Z2151⟩,(R u49 Z2895 49)⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4553,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u93 Z1489 93),Z6012,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2360 109),Z7490,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3050⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4825 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1761,Z6412,Z1761,Z1761⟩,⟨(R u49 Z2591 49),(R Z7643 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3320⟩,⟨⟨(R u93 Z1082 93),(R (R (R Z4901 u8 8) u60 60) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1946,Z6660,Z1946,Z1946⟩,⟨Z2777,(R Z7797 u108 108),Z2777,Z2777⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4002 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1354,(R Z5723 u96 96),Z1354,Z1354⟩,⟨Z2189,(R Z7127 u64 64),Z2189,Z2189⟩,Z2976⟩,⟨⟨(R u76 Z489 76),Z4660,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z6120,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u49 Z2493 49),Z7520,(R u49 Z2493 49),(R u49 Z2493 49)⟩,(R Z3104 u108 108)⟩,⟨⟨Z926,(R (R Z4843 u8 8) u72 72),Z926,Z926⟩,⟨Z1819,(R Z6476 u24 24),Z1819,Z1819⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z7680 u24 24),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3373⟩,⟨⟨Z1137,(R Z5491 u60 60),Z1137,Z1137⟩,⟨Z1971,Z6766,Z1971,Z1971⟩,Z2802,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3764,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1183,Z5547,Z1183,Z1183⟩,⟨(R u39 Z2036 39),Z6851,(R u39 Z2036 39),(R u39 Z2036 39)⟩,Z2846⟩,⟨⟨(R u84 (R u76 Z187 76) 84),(R (R Z4041 u8 8) u72 72),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1406,(R Z5787 u60 60),Z1406,Z1406⟩,⟨Z2243,(R Z7264 u64 64),Z2243,Z2243⟩,Z2999⟩,⟨⟨(R u76 Z541 76),(R Z4723 u60 60),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6240,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2524 49),(R Z7545 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3208⟩,⟨⟨(R u84 Z1020 84),(R (R (R Z4865 u8 8) u60 60) u72 72),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1845,(R Z6544 u108 108),Z1845,Z1845⟩,⟨(R u49 Z2682 49),Z7737,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3837,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1251 u72 72) u96 96),Z5623,(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R u109 Z2115 109),(R Z6882 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2880⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z4474,(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨(R u76 Z1449 76),Z5964,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2320 109),(R (R Z7336 u24 24) u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3033⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z4812 u8 8) u72 72),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1730,Z6364,Z1730,Z1730⟩,⟨(R u113 Z2556 113),(R Z7598 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3292⟩,⟨⟨(R u84 Z1036 84),(R (R (R Z4889 u8 8) u72 72) u112 112),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u45 Z1880 45),Z6608,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2762,(R Z7767 u64 64),Z2762,Z2762⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3878,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1327,(R Z5690 u60 60),Z1327,Z1327⟩,⟨Z2157,Z7039,Z2157,Z2157⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4568,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1495 93),(R Z6028 u64 64),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7494 u108 108),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3082⟩,⟨⟨Z883,(R (R Z4829 u8 8) u72 72),Z883,Z883⟩,⟨(R u39 Z1770 39),Z6428,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2605 113),(R (R Z7651 u24 24) u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3326⟩,⟨⟨Z1114,Z5421,Z1114,Z1114⟩,⟨Z1951,Z6676,Z1951,Z1951⟩,⟨Z2781,Z7810,Z2781,Z2781⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4009 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1358,(R Z5736 u96 96),Z1358,Z1358⟩,⟨Z2199,Z7165,Z2199,Z2199⟩,Z2983⟩,⟨⟨(R u78 (R u76 Z497 76) 78),Z4672,(R u78 (R u76 Z497 76) 78),(R u78 (R u76 Z497 76) 78)⟩,⟨(R u29 Z1554 29),Z6148,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2498 49),(R Z7524 u108 108),(R u49 Z2498 49),(R u49 Z2498 49)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z936,(R (R Z4847 u8 8) u72 72),Z936,Z936⟩,⟨Z1823,(R (R Z6492 u24 24) u64 64),Z1823,Z1823⟩,⟨Z2660,(R (R Z7687 u24 24) u64 64),Z2660,Z2660⟩,Z3413⟩,⟨⟨Z1142,Z5498,Z1142,Z1142⟩,⟨Z1975,Z6797,Z1975,Z1975⟩,Z2815,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3773,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1191,Z5586,Z1191,Z1191⟩,⟨Z2044,(R Z6856 u108 108),Z2044,Z2044⟩,Z2867⟩,⟨⟨(R u1 Z206 1),(R (R Z4047 u8 8) u72 72),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1410,Z5801,Z1410,Z1410⟩,⟨(R Z2263 u60 60),Z7285,(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3016⟩,⟨⟨(R u76 Z548 76),(R (R Z4799 u8 8) u72 72),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1659,Z6256,Z1659,Z1659⟩,⟨(R u49 Z2528 49),(R Z7550 u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u84 Z1024 84),(R (R Z4870 u8 8) u72 72),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1854,Z6560,Z1854,Z1854⟩,⟨(R u113 Z2713 113),(R Z7741 u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3852,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1281 93),(R Z5647 u60 60),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2128 109),Z6950,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2884⟩,⟨⟨(R u78 Z290 78),(R Z4496 u112 112),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u84 (R u76 Z1459 76) 84),(R Z5984 u24 24),(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z7353,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3038⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R Z4816 u8 8) u72 72),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1737,Z6380,Z1737,Z1737⟩,⟨(R u49 Z2576 49),(R (R Z7617 u64 64) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R Z3312 u96 96)⟩,⟨⟨(R u84 Z1041 84),(R (R Z4893 u8 8) u72 72),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1920 u103 103),(R Z6628 u64 64),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2769,(R Z7776 u108 108),Z2769,Z2769⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3882,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1341,Z5697,Z1341,Z1341⟩,⟨Z2180,Z7084,Z2180,Z2180⟩,Z2942⟩,⟨⟨(R u65 Z434 65),Z4595,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1502 29),Z6080,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2446,(R Z7503 u24 24),Z2446,Z2446⟩,Z3089⟩,⟨⟨(R Z905 u20 20),(R (R Z4834 u8 8) u72 72),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1800,Z6444,Z1800,Z1800⟩,⟨(R u113 Z2615 113),(R (R Z7659 u24 24) u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3335⟩,⟨⟨(R Z1119 u24 24),(R Z5443 u96 96),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1960,(R Z6700 u64 64),Z1960,Z1960⟩,⟨Z2785,(R (R Z7831 u64 64) u108 108),Z2785,Z2785⟩,Z3639⟩⟩,⟨⟨⟨Z141,(R (R Z4023 u8 8) u72 72),Z141,Z141⟩,⟨Z1366,(R Z5749 u96 96),Z1366,Z1366⟩,⟨Z2229,Z7206,Z2229,Z2229⟩,Z2987⟩,⟨⟨(R u76 Z501 76),(R Z4684 u60 60),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1564 29),Z6184,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2508 113),(R Z7532 u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z960 u20 20),(R (R (R Z4852 u8 8) u72 72) u96 96),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1827,(R Z6508 u108 108),Z1827,Z1827⟩,⟨(R u84 Z2664 84),(R Z7698 u108 108),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3427⟩,⟨⟨Z1148,(R Z5521 u96 96),Z1148,Z1148⟩,⟨(R u39 Z1987 39),(R Z6817 u64 64),(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z2822,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3797,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1197,Z5596,Z1197,Z1197⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z6864 u108 108),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,Z2871⟩,⟨⟨(R u65 Z227 65),Z4415,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1414,Z5816,Z1414,Z1414⟩,⟨(R u45 Z2299 45),Z7310,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3021 u60 60)⟩,⟨⟨(R u76 Z593 76),(R (R Z4803 u8 8) u72 72),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6276,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2532 49),(R Z7567 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3246⟩,⟨⟨(R u84 Z1028 84),(R (R Z4874 u8 8) u72 72),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1865 u108 108),(R Z6576 u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2731,(R Z7747 u64 64),Z2731,Z2731⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1293 93),(R Z5662 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2140,(R Z6970 u64 64),Z2140,Z2140⟩,Z2889⟩,⟨⟨Z300,(R Z4528 u96 96),Z300,Z300⟩,⟨(R u93 Z1484 93),Z6000,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2332 45),(R Z7370 u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3046⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R (R Z4821 u8 8) u72 72) u112 112),(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨Z1755,Z6396,Z1755,Z1755⟩,⟨(R u49 Z2586 49),(R (R Z7636 u24 24) u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨Z1065,(R (R (R Z4897 u8 8) u72 72) u112 112),Z1065,Z1065⟩,⟨Z1936,(R Z6644 u108 108),Z1936,Z1936⟩,⟨Z2773,(R Z7786 u64 64),Z2773,Z2773⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3886,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1348,(R (R Z5714 u60 60) u96 96),Z1348,Z1348⟩,⟨(R Z2185 u108 108),(R Z7088 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R Z2968 u60 60)⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4619,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u29 Z1509 29),Z6104,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z7512,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,(R Z3099 u108 108)⟩,⟨⟨(R u84 Z921 84),(R (R (R Z4838 u8 8) u72 72) u96 96),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1814 u103 103),(R Z6460 u24 24),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2628,(R (R Z7668 u24 24) u108 108),Z2628,Z2628⟩,Z3353⟩,⟨⟨Z1128,(R Z5457 u96 96),Z1128,Z1128⟩,⟨Z1966,(R Z6724 u108 108),Z1966,Z1966⟩,⟨(R u39 Z2795 39),(R Z7848 u64 64),(R u39 Z2795 39),(R u39 Z2795 39)⟩,Z3647⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R (R Z4032 u8 8) u72 72) u112 112),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1376,Z5755,Z1376,Z1376⟩,⟨Z2234,(R (R Z7237 u24 24) u64 64),Z2234,Z2234⟩,Z2991⟩,⟨⟨Z505,(R Z4694 u112 112),Z505,Z505⟩,⟨(R u29 Z1568 29),Z6200,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2513 113),Z7537,(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u84 Z970 84),(R (R (R (R Z4856 u8 8) u60 60) u72 72) u96 96),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1831,Z6524,Z1831,Z1831⟩,⟨(R u84 Z2669 84),Z7725,(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3463⟩,⟨⟨Z1166,Z5528,Z1166,Z1166⟩,⟨(R (R u39 Z1998 39) u47 47),Z6839,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,Z2835,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3761,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1179,(R Z5541 u96 96),Z1179,Z1179⟩,⟨(R u39 Z2032 39),Z6848,(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z2840⟩,⟨⟨(R u84 Z177 84),(R (R (R Z4038 u8 8) u60 60) u72 72),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1396,(R Z5783 u60 60),Z1396,Z1396⟩,⟨(R Z2239 u108 108),(R Z7250 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z2996⟩,⟨⟨(R u15 Z530 15),(R Z4711 u60 60),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R (R Z1604 u79 79) u96 96),Z6224,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u113 Z2521 113),Z7542,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3205⟩,⟨⟨(R u84 Z1016 84),(R (R Z4862 u8 8) u72 72),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1836,Z6536,Z1836,Z1836⟩,⟨(R u84 Z2674 84),(R Z7734 u108 108),(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3827,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1231,Z5615,Z1231,Z1231⟩,⟨(R u45 Z2084 45),(R Z6873 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2876⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z4456,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1443,(R Z5861 u60 60),Z1443,Z1443⟩,⟨(R u109 Z2316 109),(R Z7320 u24 24),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3030⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4809 u8 8) u72 72),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1712,Z6352,Z1712,Z1712⟩,⟨(R u113 Z2553 113),Z7588,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3261⟩,⟨⟨(R u84 Z1033 84),(R (R (R Z4886 u8 8) u60 60) u72 72),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1871,Z6596,Z1871,Z1871⟩,⟨Z2750,(R (R Z7753 u64 64) u108 108),Z2750,Z2750⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1321,Z5673,Z1321,Z1321⟩,⟨Z2152,(R (R Z7021 u64 64) u108 108),Z2152,Z2152⟩,Z2916⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z4561,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1490 93),Z6016,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2361 109),Z7491,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3051⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4826 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1762,Z6416,Z1762,Z1762⟩,⟨(R u113 Z2602 113),(R Z7644 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3323⟩,⟨⟨(R u93 Z1083 93),(R (R (R Z4902 u8 8) u60 60) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1947,Z6664,Z1947,Z1947⟩,⟨Z2778,(R Z7801 u108 108),Z2778,Z2778⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4005 u8 8) u72 72) u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1355,(R Z5724 u96 96),Z1355,Z1355⟩,⟨Z2193,(R Z7130 u108 108),Z2193,Z2193⟩,Z2978⟩,⟨⟨(R u78 Z491 78),(R Z4663 u60 60),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u93 Z1535 93),(R Z6124 u24 24),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2494 49),(R Z7521 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3105⟩,⟨⟨Z927,(R (R (R Z4844 u8 8) u72 72) u112 112),Z927,Z927⟩,⟨Z1820,(R Z6480 u24 24),Z1820,Z1820⟩,⟨(R (R Z2653 u20 20) u60 60),(R (R Z7681 u24 24) u64 64),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,Z3375⟩,⟨⟨Z1139,Z5492,Z1139,Z1139⟩,⟨Z1972,Z6770,Z1972,Z1972⟩,(R u39 Z2803 39),Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3765,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1184,Z5552,Z1184,Z1184⟩,⟨(R u39 Z2038 39),Z6853,(R u39 Z2038 39),(R u39 Z2038 39)⟩,Z2852⟩,⟨⟨Z194,(R (R Z4042 u8 8) u72 72),Z194,Z194⟩,⟨Z1407,Z5798,Z1407,Z1407⟩,⟨Z2244,Z7269,Z2244,Z2244⟩,Z3011⟩,⟨⟨(R u76 Z542 76),(R Z4727 u60 60),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6244,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2525 49),(R Z7546 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3209⟩,⟨⟨(R u84 Z1021 84),(R (R Z4866 u8 8) u72 72),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1847,Z6548,Z1847,Z1847⟩,⟨(R u49 Z2687 49),Z7738,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3843,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1254,Z5634,Z1254,Z1254⟩,⟨(R u109 Z2116 109),Z6887,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2881⟩,⟨⟨(R Z272 u14 14),Z4476,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u84 (R u76 Z1453 76) 84),Z5968,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u109 Z2322 109),(R Z7341 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3034⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z4813 u8 8) u72 72),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1734,Z6368,Z1734,Z1734⟩,⟨(R u113 Z2557 113),(R Z7604 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3295⟩,⟨⟨(R u84 Z1037 84),(R (R Z4890 u8 8) u72 72),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u109 Z1905 109),Z6612,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2763,(R Z7769 u108 108),Z2763,Z2763⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3879,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1329,Z5691,Z1329,Z1329⟩,⟨Z2158,Z7054,Z2158,Z2158⟩,(R u113 Z2933 113)⟩,⟨⟨Z406,Z4574,Z406,Z406⟩,⟨(R u93 Z1497 93),Z6036,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z7495,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3083⟩,⟨⟨Z900,(R (R Z4831 u8 8) u72 72),Z900,Z900⟩,⟨(R u39 Z1771 39),Z6432,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u113 Z2612 113),(R Z7652 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3327⟩,⟨⟨(R Z1116 u24 24),Z5422,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1954,Z6680,Z1954,Z1954⟩,⟨Z2782,(R Z7816 u64 64),Z2782,Z2782⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4011 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1359,(R Z5737 u96 96),Z1359,Z1359⟩,⟨Z2203,(R Z7169 u64 64),Z2203,Z2203⟩,Z2984⟩,⟨⟨(R u78 (R u76 Z498 76) 78),(R Z4676 u112 112),(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨(R u29 Z1555 29),(R Z6168 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2505 49),Z7525,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z957 u20 20),(R (R Z4848 u8 8) u72 72),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1824,Z6496,Z1824,Z1824⟩,⟨(R u84 Z2661 84),Z7688,(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3417⟩,⟨⟨Z1143,Z5504,Z1143,Z1143⟩,⟨Z1976,Z6798,Z1976,Z1976⟩,Z2817,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3774,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1193,Z5588,Z1193,Z1193⟩,⟨Z2047,Z6857,Z2047,Z2047⟩,Z2868⟩,⟨⟨(R u1 Z207 1),Z4314,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1411,(R Z5804 u60 60),Z1411,Z1411⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z7291 u64 64),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,Z3017⟩,⟨⟨Z554,(R (R Z4800 u8 8) u72 72),Z554,Z554⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6260,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2529 49),(R (R Z7551 u64 64) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u84 Z1025 84),(R (R (R Z4871 u8 8) u72 72) u112 112),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1856,Z6564,Z1856,Z1856⟩,⟨(R u113 Z2714 113),Z7742,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1286 93),Z5648,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2133,Z6951,Z2133,Z2133⟩,Z2886⟩,⟨⟨(R u78 Z291 78),Z4500,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u29 Z1468 29),Z5988,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2329,(R Z7361 u64 64),Z2329,Z2329⟩,Z3042⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R Z4817 u8 8) u72 72),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨Z1749,Z6384,Z1749,Z1749⟩,⟨(R u49 Z2577 49),Z7625,(R u49 Z2577 49),(R u49 Z2577 49)⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z4894 u8 8) u72 72) u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1924,(R Z6632 u108 108),Z1924,Z1924⟩,⟨Z2770,(R Z7779 u108 108),Z2770,Z2770⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3883,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1342,Z5704,Z1342,Z1342⟩,⟨Z2182,Z7085,Z2182,Z2182⟩,Z2946⟩,⟨⟨(R u65 Z440 65),Z4600,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1504 29),Z6084,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z7504 u24 24),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3091⟩,⟨⟨(R Z906 u20 20),(R (R (R Z4835 u8 8) u60 60) u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1811,(R Z6448 u64 64),Z1811,Z1811⟩,⟨(R u113 Z2616 113),(R (R Z7660 u24 24) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3339⟩,⟨⟨Z1120,Z5447,Z1120,Z1120⟩,⟨Z1961,Z6704,Z1961,Z1961⟩,⟨Z2786,Z7835,Z2786,Z2786⟩,Z3641⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R (R Z4027 u8 8) u72 72),(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1368,(R (R Z5750 u60 60) u96 96),Z1368,Z1368⟩,⟨Z2231,Z7207,Z2231,Z2231⟩,Z2988⟩,⟨⟨(R u78 Z502 78),Z4687,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z6188 u24 24),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2509 113),Z7533,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3158⟩,⟨⟨(R u84 Z967 84),(R (R (R Z4853 u8 8) u72 72) u96 96),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1828,Z6512,Z1828,Z1828⟩,⟨Z2665,(R Z7704 u64 64),Z2665,Z2665⟩,Z3430⟩,⟨⟨Z1160,Z5522,Z1160,Z1160⟩,⟨(R u39 Z1989 39),(R (R Z6828 u24 24) u64 64),(R u39 Z1989 39),(R u39 Z1989 39)⟩,Z2828,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3799,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1198,(R Z5598 u96 96),Z1198,Z1198⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),(R Z6865 u108 108),(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,Z2872⟩,⟨⟨(R u65 Z232 65),Z4422,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R Z5847 u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z7311,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,(R Z3023 u60 60)⟩,⟨⟨(R u76 Z594 76),(R (R Z4804 u8 8) u72 72),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6280,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2549 113),(R (R Z7571 u24 24) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3255⟩,⟨⟨(R u84 Z1029 84),(R (R Z4875 u8 8) u72 72),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1866 u108 108),Z6580,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2734,(R Z7748 u108 108),Z2734,Z2734⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1299 93),Z5666,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2144,(R (R Z6981 u24 24) u64 64),Z2144,Z2144⟩,Z2891⟩,⟨⟨(R u15 Z314 15),(R Z4532 u96 96),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u93 Z1485 93),(R Z6003 u108 108),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2334 45),(R Z7376 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3047⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4822 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1756,(R Z6400 u64 64),Z1756,Z1756⟩,⟨(R u49 Z2588 49),(R Z7640 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3317⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z4898 u8 8) u60 60) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1937,(R Z6648 u108 108),Z1937,Z1937⟩,⟨Z2774,Z7789,Z2774,Z2774⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3950,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1349,(R Z5716 u96 96),Z1349,Z1349⟩,⟨(R Z2186 u108 108),Z7089,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R Z2970 u60 60)⟩,⟨⟨(R Z483 u12 12),Z4652,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1531 93),Z6108,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z7513,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u84 Z922 84),(R (R Z4839 u8 8) u72 72),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1815,(R Z6464 u24 24),Z1815,Z1815⟩,⟨(R Z2649 u60 60),(R (R Z7670 u24 24) u108 108),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3355⟩,⟨⟨Z1131,(R Z5458 u96 96),Z1131,Z1131⟩,⟨Z1967,(R Z6730 u64 64),Z1967,Z1967⟩,Z2796,Z3649⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R (R Z4033 u8 8) u72 72),(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1380,Z5768,Z1380,Z1380⟩,⟨Z2235,(R Z7241 u108 108),Z2235,Z2235⟩,Z2992⟩,⟨⟨Z512,(R Z4696 u112 112),Z512,Z512⟩,⟨(R u29 (R u15 Z1569 15) 29),Z6204,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2514 113),(R Z7538 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u84 Z971 84),(R (R (R Z4857 u8 8) u72 72) u96 96),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1832,Z6528,Z1832,Z1832⟩,⟨(R u84 Z2670 84),(R Z7726 u64 64),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3464⟩,⟨⟨Z1167,(R Z5529 u60 60),Z1167,Z1167⟩,⟨(R (R u39 Z1999 39) u47 47),Z6840,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,(R Z2836 u103 103),Z3741⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27030 ok27030)
