import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s36468 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424537) (lf 129752305074196) (lf 57349)) (node (lf 33537050976269) (lf 900818892459933748) (lf 33537050976269) (lf 33537050976269)) (node (lf 4228309023) (lf 8264952078723155656732) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 747682759824424974) (lf 6376054815) (lf 6376054815))) (node (node (lf 79791760533807327459983364) (lf 3375437) (lf 127556503011396) (lf 79791760533807327459983364)) (node (lf 15637880999) (lf 14362894422) (lf 15637880999) (lf 15637880999)) (node (lf 44535120453701) (lf 7896071241543333707806) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449944167) (lf 15838961772) (lf 7449944167) (lf 7449944167))) (node (node (lf 96217938911367) (lf 3408255) (lf 8781695121958818873412) (lf 96217938911367)) (node (lf 92487031301390908245950482) (lf 9371756716550672252944) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8707854109071898132620) (lf 7379517383576880857140) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315529777) (lf 1044942876092203076) (lf 7315529777) (lf 7315529777))) (node (node (lf 117110136348821) (lf 1143997876691820568) (lf 117110136348821) (lf 117110136348821)) (node (lf 106115288719541) (lf 98966247473176) (lf 106115288719541) (lf 106115288719541)) (node (lf 14430150857) (lf 123158187999296) (lf 14430150857) (lf 14430150857)) (node (lf 1908921) (lf 7231952413996934955016) (lf 1908921) (lf 1908921)))) (node (node (node (lf 1597587) (lf 3309861) (lf 130851950936086) (lf 1597587)) (node (lf 10551960982613777399822) (lf 864791194952532022) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11806208975238779568176) (lf 9371810766343270563868) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 17248821471) (lf 1130494775867523092) (lf 17248821471) (lf 17248821471))) (node (node (lf 7379382255801213173892) (lf 3490139) (lf 17181573200) (lf 7379382255801213173892)) (node (lf 1433771) (lf 1144037461594194016) (lf 1433771) (lf 1433771)) (node (lf 14027399367) (lf 123155906297886) (lf 14027399367) (lf 14027399367)) (node (lf 16577781959) (lf 1130512369127571492) (lf 16577781959) (lf 16577781959))) (node (node (lf 44533509398541) (lf 783715955024183312) (lf 1153056757825585222) (lf 44533509398541)) (node (lf 93089501971846011145191444) (lf 112159850332176) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123709085524113) (lf 7896107282434980642868) (lf 123709085524113) (lf 123709085524113)) (node (lf 7852564533) (lf 1130534361642156102) (lf 7852564533) (lf 7852564533))) (node (node (lf 47832447049751) (lf 918841536836894748) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526425) (lf 7896071238244798824472) (lf 12953526425) (lf 12953526425)) (node (lf 1008923978503880856) (lf 9371954905720602493000) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 141304358887647) (lf 8707800026287440527368) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 13221568645) (lf 3391797) (lf 107763145932836) (lf 13221568645)) (node (lf 1315106070263537698) (lf 900827140743299136) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 1614019) (lf 7896161312436369653788) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 137998776008726) (lf 1990887) (lf 1990887))) (node (node (lf 42333143932933) (lf 3178857) (lf 891813885987192880) (lf 42333143932933)) (node (lf 129754989887628) (lf 6641530507245635469328) (lf 129754989887628) (lf 129754989887628)) (node (lf 7181279307) (lf 7084369475098456277038) (lf 7181279307) (lf 7181279307)) (node (lf 16040943787) (lf 1130534359494672422) (lf 16040943787) (lf 16040943787))) (node (node (lf 10134659219) (lf 1144021517400522768) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 7379400274593406222360) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135158341) (lf 7527136373262611120182) (lf 64327135158341) (lf 64327135158341)) (node (lf 13798732086116386258998) (lf 1130534363923857512) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 118209782145159) (lf 878301993499017246) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548443) (lf 8265096191712208519192) (lf 1548443) (lf 1548443)) (node (lf 1827019) (lf 139653010145376) (lf 1827019) (lf 1827019)) (node (lf 3227907) (lf 127552744914956) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764917767) (lf 3522881) (lf 13153894448) (lf 4764917767)) (node (lf 10846928735012479320070) (lf 13423108168) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8412670172896167502018) (lf 7084360459103108497438) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693605) (lf 16845684774) (lf 7315693605) (lf 7315693605))) (node (node (lf 112710479093893) (lf 3252619) (lf 8560172056890246201400) (lf 112710479093893)) (node (lf 91277957943850287122169870) (lf 9371657637358869921808) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939109294114947084) (lf 112161863598126) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203773485231) (lf 138005084799024) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46732801187861) (lf 878307490654584856) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107859607) (lf 8264852997332330070040) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104422856248672326) (lf 123157516910646) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249001717) (lf 9002677715489687502856) (lf 17249001717) (lf 17249001717))) (node (node (lf 101715094462613) (lf 810743601377476654) (lf 101715094462613) (lf 101715094462613)) (node (lf 532541) (lf 6641611578635998052380) (lf 532541) (lf 532541)) (node (lf 6241820701) (lf 738675560435449868) (lf 6241820701) (lf 6241820701)) (node (lf 3195149) (lf 127552879132686) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1138821) (lf 3473693) (lf 17181081620) (lf 1138821)) (node (lf 10478164998020038606860) (lf 12080144436) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8523341855) (lf 7527091322972686172188) (lf 8523341855) (lf 8523341855)) (node (lf 15101321375) (lf 1130511268139532302) (lf 15101321375) (lf 15101321375))) (node (node (lf 9740205143287027277828) (lf 3490125) (lf 17181474884) (lf 9740205143287027277828)) (node (lf 15637717129) (lf 17047249022) (lf 15637717129) (lf 15637717129)) (node (lf 44535120453641) (lf 109961766567966) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986864231) (lf 16846323828) (lf 7986864231) (lf 7986864231))) (node (node (lf 783713206245908618) (lf 3539327) (lf 1153056757691367492) (lf 783713206245908618)) (node (lf 12282388627) (lf 7822239221555506102288) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395977) (lf 7896026217641687826484) (lf 53331750395977) (lf 53331750395977)) (node (lf 1657384043480219696) (lf 1130534361507938372) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 7822230220957885309074) (lf 734173611149213724) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953526455) (lf 7084369463003828371480) (lf 12953526455) (lf 12953526455)) (node (lf 15101255833) (lf 9371900858127027437632) (lf 15101255833) (lf 15101255833)) (node (lf 2056427) (lf 7674728314962298044424) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1409359877) (lf 3227943) (lf 1153022669743390742) (lf 1409359877)) (node (lf 999903581552459926) (lf 900827140072210486) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1441187619047669808) (lf 7896107269240841109532) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 141302345474257) (lf 1130511268542185492) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 5033287691) (lf 3408225) (lf 135255768875116) (lf 5033287691)) (node (lf 15772016811) (lf 5829855753602429288464) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147913) (lf 8265105202209998159902) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 137999849750566) (lf 1908841) (lf 1908841))) (node (node (lf 79724190736521) (lf 878307490117713936) (lf 1153049061915164752) (lf 79724190736521)) (node (lf 99517816152213) (lf 116557896908816) (lf 99517816152213) (lf 99517816152213)) (node (lf 123159329734800) (lf 7896125296833490157620) (lf 123159329734800) (lf 123159329734800)) (node (lf 16443662517) (lf 140754334302278) (lf 16443662517) (lf 16443662517))) (node (node (lf 100615582834835) (lf 954852741669879836) (lf 100615582834835) (lf 100615582834835)) (node (lf 516157) (lf 7822320290746845429784) (lf 516157) (lf 516157)) (node (lf 761883) (lf 139651667968076) (lf 761883) (lf 761883)) (node (lf 9445881521099733975230) (lf 8707908112678497615880) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11074183301) (lf 3178809) (lf 130852890460196) (lf 11074183301)) (node (lf 1351813) (lf 13087801408) (lf 1351813) (lf 1351813)) (node (lf 1613893) (lf 9371909845535072895004) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 891797948437413910) (lf 1925315) (lf 1925315))) (node (node (lf 9731940491) (lf 3506539) (lf 140750776483888) (lf 9731940491)) (node (lf 61026184060971) (lf 85771570872336) (lf 61026184060971) (lf 61026184060971)) (node (lf 13758980235) (lf 7822239238048180518958) (lf 13758980235) (lf 13758980235)) (node (lf 893035) (lf 138001057775664) (lf 893035) (lf 893035))) (node (node (lf 14161207443) (lf 711652308504789016) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508519) (lf 7895909108658213191704) (lf 65424767508519) (lf 65424767508519)) (node (lf 12544308438262509879364) (lf 8265006136212335362102) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577880279) (lf 1130537662861443182) (lf 16577880279) (lf 16577880279))) (node (node (lf 7896026202252887867526) (lf 918821190502998046) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564827) (lf 9371954879332323426328) (lf 1564827) (lf 1564827)) (node (lf 2056403) (lf 10402988040) (lf 2056403) (lf 2056403)) (node (lf 3326211) (lf 1153035863212032012) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208302727) (lf 3227973) (lf 15972810800) (lf 11208302727)) (node (lf 12282355879) (lf 1008916274136809507) (lf 12282355879) (lf 12282355879)) (node (lf 8412670172895966150788) (lf 7896017198347805163550) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906709733) (lf 16845832248) (lf 15906709733) (lf 15906709733))) (node (node (lf 1171471) (lf 3449251) (lf 7674737355146901635140) (lf 1171471)) (node (lf 855780147877691534) (lf 7379481334988652527632) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912724082829) (lf 9371864819434403758126) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407344877742) (lf 17181925424) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117108257235091) (lf 918817891967852568) (lf 117108257235091) (lf 117108257235091)) (node (lf 7010591510958326464662) (lf 7084333434206809341976) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430134471) (lf 9371909859828724056118) (lf 14430134471) (lf 14430134471)) (node (lf 17249001657) (lf 8559964864919107715080) (lf 17249001657) (lf 17249001657))) (node (node (lf 10268876937) (lf 918829986595848227) (lf 10268876937) (lf 10268876937)) (node (lf 12953559221) (lf 7527055294175667142684) (lf 12953559221) (lf 12953559221)) (node (lf 15101305045) (lf 1130511268005314572) (lf 15101305045) (lf 15101305045)) (node (lf 3244303) (lf 1153035863346249742) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1138823) (lf 3408159) (lf 1153055654958497812) (lf 1138823)) (node (lf 990878240020267148) (lf 963869287243235380) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17114341567) (lf 8264961085922410414108) (lf 17114341567) (lf 17114341567)) (node (lf 1843297) (lf 1044920335231418382) (lf 1843297) (lf 1843297))) (node (node (lf 84122371432581) (lf 3473749) (lf 134153707094086) (lf 84122371432581)) (node (lf 127554490237064) (lf 1008922871206674499) (lf 127554490237064) (lf 127554490237064)) (node (lf 57729259970569) (lf 9371846796239801221150) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798631) (lf 2097307) (lf 7986798631) (lf 7986798631))) (node (node (lf 9346855575561) (lf 684626310546522128) (lf 9076734941847163109446) (lf 9346855575561)) (node (lf 1482805) (lf 7527136352371890192400) (lf 1482805) (lf 1482805)) (node (lf 5436448785) (lf 105565196386356) (lf 5436448785) (lf 5436448785)) (node (lf 16443662515) (lf 140750642962500) (lf 16443662515) (lf 16443662515))) (node (node (lf 17044108140563) (lf 878297595318222876) (lf 17044108140563) (lf 17044108140563)) (node (lf 1515703) (lf 7822239225953552613400) (lf 1515703) (lf 1515703)) (node (lf 1843413) (lf 112163608428616) (lf 1843413) (lf 1843413)) (node (lf 208914457788476) (lf 9076680864566774104072) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 2483134469) (lf 3162411) (lf 7674737329858134196246) (lf 2483134469)) (node (lf 319523) (lf 13087719478) (lf 319523) (lf 319523)) (node (lf 140750441922748) (lf 7822338307344378200092) (lf 140750441922748) (lf 140750441922748)) (node (lf 843843) (lf 1044920335634071572) (lf 843843) (lf 843843))) (node (node (lf 13624270987) (lf 3514795) (lf 135256305746036) (lf 13624270987)) (node (lf 15906349221) (lf 7084234350616960499728) (lf 15906349221) (lf 15906349221)) (node (lf 15638012101) (lf 7084360467899201519662) (lf 15638012101) (lf 15638012101)) (node (lf 1908965) (lf 891803996086911014) (lf 1908965) (lf 1908965))) (node (node (lf 79724123619464) (lf 918841536031588368) (lf 1153056758496673872) (lf 79724123619464)) (node (lf 134702591025317) (lf 8265096187314162008080) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430150867) (lf 117659824472116) (lf 14430150867) (lf 14430150867)) (node (lf 134705544077493) (lf 1071971070926241872) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 100615582834823) (lf 1144003926019784732) (lf 100615582834823) (lf 100615582834823)) (node (lf 516147) (lf 7822338305145354944536) (lf 516147) (lf 516147)) (node (lf 680011) (lf 8265105227498765598796) (lf 680011) (lf 680011)) (node (lf 17249067201) (lf 1153051256106614792) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1006706695) (lf 3506491) (lf 107763280150566) (lf 1006706695)) (node (lf 15369281669) (lf 1008911876090232867) (lf 15369281669) (lf 15369281669)) (node (lf 97926681079912863791333380) (lf 7084333437505344225310) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 1130531059885998102) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13758472331) (lf 3457393) (lf 140751447654448) (lf 13758472331)) (node (lf 61026184060943) (lf 6641539514444890226704) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928551710733) (lf 7527136368864564609070) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315693645) (lf 138001997414448) (lf 7315693645) (lf 7315693645))) (node (node (lf 29139004465171) (lf 810737553325326360) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424633159703) (lf 6641539518842936737816) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443416773) (lf 8265042165009354391606) (lf 16443416773) (lf 16443416773)) (node (lf 17114783927) (lf 76974940848136) (lf 17114783927) (lf 17114783927))) (node (node (lf 31337759301653) (lf 13087522846) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056371) (lf 7084261378811794538524) (lf 2056371) (lf 2056371)) (node (lf 9224371956932425629850) (lf 936833943771676680) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3482023) (lf 82472901722126) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355835527) (lf 3162439) (lf 108863999754296) (lf 13355835527)) (node (lf 15503646887) (lf 954875284275494988) (lf 15503646887) (lf 15503646887)) (node (lf 98531217821732469624815622) (lf 7379517371482252951582) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443613413) (lf 13288128539) (lf 16443613413) (lf 16443613413))) (node (node (lf 81604190059559036492267526) (lf 3391869) (lf 9076689904751377694788) (lf 81604190059559036492267526)) (node (lf 1071961176664227982) (lf 8264925050528321617936) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130306155323589) (lf 139649654702126) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976937) (lf 1130533261190987832) (lf 7449976937) (lf 7449976937))) (node (node (lf 86321931657349) (lf 13087473688) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651826838) (lf 7822203197156533583896) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577650887) (lf 7822320312737077985344) (lf 16577650887) (lf 16577650887)) (node (lf 2105589) (lf 108860778528776) (lf 2105589) (lf 2105589))) (node (node (lf 237595) (lf 1008901984982138926) (lf 237595) (lf 237595)) (node (lf 12685058205) (lf 8264925057125391384604) (lf 12685058205) (lf 12685058205)) (node (lf 14832803997) (lf 1044920335097200652) (lf 14832803997) (lf 14832803997)) (node (lf 3490065) (lf 82473304375316) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204363) (lf 3178789) (lf 108861718052886) (lf 1204363)) (node (lf 1302559) (lf 1008913530995081268) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 105563585773596) (lf 12819226783) (lf 12819226783)) (node (lf 1585320401457348688) (lf 9932333076) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 10268844169) (lf 3490135) (lf 129756331606096) (lf 10268844169)) (node (lf 1400875) (lf 1144030866671910996) (lf 1400875) (lf 1400875)) (node (lf 114912455614661) (lf 8265060166213724373022) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257831) (lf 828752501791981604) (lf 15638257831) (lf 15638257831))) (node (node (lf 44531361898505) (lf 878287698908119056) (lf 9076843028238220197958) (lf 44531361898505)) (node (lf 31339638464533) (lf 9371810759746200797200) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223377) (lf 9371810779537410097204) (lf 6510223377) (lf 6510223377)) (node (lf 2007157) (lf 1044943975603830854) (lf 2007157) (lf 2007157))) (node (node (lf 30238650327059) (lf 864780749122306076) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953526453) (lf 7379562404179991855128) (lf 12953526453) (lf 12953526453)) (node (lf 1843401) (lf 123158724870216) (lf 1843401) (lf 1843401)) (node (lf 1720444884026638398) (lf 8707754990291166740488) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 4630814725) (lf 3408175) (lf 1153035863883120662) (lf 4630814725)) (node (lf 1368227) (lf 1008906383028650038) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 116558702215196) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 10403102742) (lf 1990885) (lf 1990885))) (node (node (lf 15944059559947) (lf 3228003) (lf 8707908128071660404772) (lf 15944059559947)) (node (lf 129754989936804) (lf 7822104113566684741648) (lf 129754989936804) (lf 129754989936804)) (node (lf 14027399305) (lf 7822230230848925761582) (lf 14027399305) (lf 14027399305)) (node (lf 13355938164705535279146) (lf 1044926383417786406) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 114358941221000) (lf 954842291477438480) (lf 1153052362329145452) (lf 114358941221000)) (node (lf 9002857885867424759972) (lf 6420169582758764707864) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 8265096207105371308084) (lf 14430134419) (lf 14430134419)) (node (lf 69826975031351) (lf 1130538760359821392) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118209782145171) (lf 810737553727979550) (lf 118209782145171) (lf 118209782145171)) (node (lf 11584834534455200006170) (lf 116558433779736) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1810635) (lf 123159530176596) (lf 1810635) (lf 1810635)) (node (lf 3162371) (lf 9395634188) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1543626759) (lf 3408193) (lf 130853024677926) (lf 1543626759)) (node (lf 1368103) (lf 1144019869408149568) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 7822203200455068467230) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258181) (lf 1130538756467507222) (lf 7047258181) (lf 7047258181))) (node (node (lf 10537279629) (lf 3309941) (lf 1071986461069115440) (lf 10537279629)) (node (lf 61026049777679) (lf 7526983229984559317008) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 8265006131814288850990) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 138004279394352) (lf 1957999) (lf 1957999))) (node (node (lf 46731190542357) (lf 819744752580083736) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730988573316399126) (lf 7526983234382605828120) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9003002017000365523092) (lf 8265060179407863906358) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310421687) (lf 6789068426640514777096) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1261021641035644936) (lf 963877533244899358) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 9224227824150015983770) (lf 7822131141761518780444) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 794717) (lf 698136016963354636) (lf 794717) (lf 794717)) (node (lf 3211529) (lf 101164599672846) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7305658333200028598407) (lf 3342663) (lf 135252279214136) (lf 7305658333200028598407)) (node (lf 12416508069) (lf 1144026468625399884) (lf 12416508069) (lf 12416508069)) (node (lf 1035937878814244998) (lf 8264961087021922041886) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443547813) (lf 16846028880) (lf 16443547813) (lf 16443547813))) (node (node (lf 87420906365063) (lf 3506557) (lf 8781587035567761784900) (lf 87420906365063)) (node (lf 3288719377) (lf 7379508356586416799760) (lf 3288719377) (lf 3288719377)) (node (lf 130305886822541) (lf 8265105211006091182126) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449944113) (lf 891820488761327684) (lf 7449944113) (lf 7449944113))) (node (node (lf 117108257235077) (lf 963877532842246168) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339772813337) (lf 6715425574329711493144) (lf 31339772813337) (lf 31339772813337)) (node (lf 122609976533143) (lf 8265060184905422045248) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007225) (lf 130851011411976) (lf 2007225) (lf 2007225))) (node (node (lf 1302683) (lf 864790088797028387) (lf 1302683) (lf 1302683)) (node (lf 4362592303) (lf 7379508363183486566428) (lf 4362592303) (lf 4362592303)) (node (lf 6510338135) (lf 698140415144149006) (lf 6510338135) (lf 6510338135)) (node (lf 3162391) (lf 107762072190996) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 286739) (lf 3375389) (lf 130851816718356) (lf 286739)) (node (lf 51129237020685) (lf 900818886352986164) (lf 51129237020685) (lf 51129237020685)) (node (lf 8523341879) (lf 9371756723147742019612) (lf 8523341879) (lf 8523341879)) (node (lf 8523603999) (lf 1130494775464869902) (lf 8523603999) (lf 8523603999))) (node (node (lf 9740205138888510980100) (lf 3391821) (lf 129755526299716) (lf 9740205138888510980100)) (node (lf 15637733513) (lf 15033172035) (lf 15637733513) (lf 15637733513)) (node (lf 57729259987013) (lf 8265006123018195828766) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986815079) (lf 15973179502) (lf 7986815079) (lf 7986815079))) (node (node (lf 6420178585566483398790) (lf 3441023) (lf 9076843027138708570180) (lf 6420178585566483398790)) (node (lf 12282405043) (lf 7084369458605781860368) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 7527091336166825705524) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7047094321) (lf 1130531062973005892) (lf 7047094321) (lf 7047094321))) (node (node (lf 117110136283269) (lf 1144003925751349272) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416639157) (lf 7896017195049270280216) (lf 12416639157) (lf 12416639157)) (node (lf 1761493) (lf 139650862661696) (lf 1761493) (lf 1761493)) (node (lf 1153056760913526968) (lf 7674674271766769500168) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 7158066364012550996100) (lf 3326245) (lf 135249997512726) (lf 7158066364012550996100)) (node (lf 86441664369572064459407374) (lf 864791188510081078) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11806208975238779568176) (lf 7527172387765978988572) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 141302345490641) (lf 85222083657748) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1006739467) (lf 3539291) (lf 129757942218856) (lf 1006739467)) (node (lf 1400971) (lf 1144037459110920259) (lf 1400971) (lf 1400971)) (node (lf 128107132035271) (lf 139648580960286) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781927) (lf 1071946881670430756) (lf 16577781927) (lf 16577781927))) (node (node (lf 44533509398537) (lf 810737552788455440) (lf 8707908152260916215888) (lf 44533509398537)) (node (lf 93091568025198314593337364) (lf 7822338300747308433424) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123159329734856) (lf 9371846808334429126708) (lf 123159329734856) (lf 123159329734856)) (node (lf 7852433461) (lf 1130537660177088582) (lf 7852433461) (lf 7852433461))) (node (node (lf 47832446984199) (lf 10940022812) (lf 47832446984199) (lf 47832446984199)) (node (lf 1581241) (lf 8265006119719660945432) (lf 1581241) (lf 1581241)) (node (lf 778333) (lf 116561923440716) (lf 778333) (lf 778333)) (node (lf 141304358887615) (lf 8781587002582412951560) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 10000375941) (lf 3424565) (lf 108862657576996) (lf 10000375941)) (node (lf 1315106069256880132) (lf 918841539252813888) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1630403) (lf 8265096193911231774748) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 1130504671606538262) (lf 1892547) (lf 1892547))) (node (node (lf 9887797105876965343236) (lf 3211625) (lf 1107986671322202160) (lf 9887797105876965343236)) (node (lf 1433647) (lf 6715317483540607893520) (lf 1433647) (lf 1433647)) (node (lf 5167996939) (lf 7379517380278345973806) (lf 5167996939) (lf 5167996939)) (node (lf 15772246187) (lf 1130537658029604902) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013707411) (lf 734172511369134104) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 7526974227183351070744) (lf 1499191) (lf 1499191)) (node (lf 64327135158293) (lf 105565330604086) (lf 64327135158293) (lf 64327135158293)) (node (lf 13798700558169410289718) (lf 1108013062084804712) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 6715326495144419672198) (lf 864780749256523806) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 2056381) (lf 9371900836136794882072) (lf 2056381) (lf 2056381)) (node (lf 2056415) (lf 8265105231896812109908) (lf 2056415) (lf 2056415)) (node (lf 3260675) (lf 129751768203276) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4765048839) (lf 3547567) (lf 13288128560) (lf 4765048839)) (node (lf 10847144912193109418018) (lf 13422362691) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 7822338331541218279556) (lf 7379508364282998194206) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564549) (lf 1269808) (lf 7852564549) (lf 7852564549))) (node (node (lf 13758472325) (lf 3277175) (lf 7674737348549831868472) (lf 13758472325)) (node (lf 91277957943850287122137102) (lf 6641611572038928285712) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827939109294114897932) (lf 7822338317239982850094) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203773452463) (lf 135250333057072) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 83418980840614172431630340) (lf 900803493189935128) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 100617327796375) (lf 9371657641756916432920) (lf 100617327796375) (lf 100617327796375)) (node (lf 12617996332616565440534) (lf 139650191573046) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2023669) (lf 82472499068936) (lf 2023669) (lf 2023669))) (node (node (lf 10268893333) (lf 819750800632234030) (lf 10268893333) (lf 10268893333)) (node (lf 4094074909) (lf 6715398554930970476572) (lf 4094074909) (lf 4094074909)) (node (lf 761933) (lf 747682759690207244) (lf 761933) (lf 761933)) (node (lf 3244301) (lf 130851414065166) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204357) (lf 3490077) (lf 8707800032884510294036) (lf 1204357)) (node (lf 85837127663780156267462668) (lf 13087703092) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575607) (lf 100066027552796) (lf 12953575607) (lf 12953575607)) (node (lf 17114587351) (lf 891797947900542990) (lf 17114587351) (lf 17114587351))) (node (node (lf 9731907719) (lf 3375445) (lf 114362497499206) (lf 9731907719)) (node (lf 15637880969) (lf 963886879429279828) (lf 15637880969) (lf 15637880969)) (node (lf 57729259986953) (lf 7822320294045380313118) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927751) (lf 16509747227) (lf 7449927751) (lf 7449927751))) (node (node (lf 783713206245908614) (lf 107212852977692) (lf 8560226107782356140102) (lf 783713206245908614)) (node (lf 16308953267) (lf 8264961079325340647440) (lf 16308953267) (lf 16308953267)) (node (lf 5436448841) (lf 8264961099116549947444) (lf 5436448841) (lf 5436448841)) (node (lf 7986913395) (lf 1098986071620747332) (lf 7986913395) (lf 7986913395))) (node (node (lf 7822230218758660702340) (lf 711654507528044572) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106115288719513) (lf 7379517368183718068248) (lf 106115288719513) (lf 106115288719513)) (node (lf 1761481) (lf 8265105220901695832128) (lf 1761481) (lf 1761481)) (node (lf 208914994790492) (lf 8560172030501967134728) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 2483101701) (lf 3260711) (lf 7305793441184017317910) (lf 2483101701)) (node (lf 999903581552459918) (lf 918834390481076278) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1441187618913452080) (lf 8265042150715703230492) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 17248821457) (lf 1130512368053829652) (lf 17248821457) (lf 17248821457))) (node (node (lf 9597722763) (lf 3440993) (lf 17181802604) (lf 9597722763)) (node (lf 15906201765) (lf 6420151563962208682000) (lf 15906201765) (lf 15906201765)) (node (lf 14027399365) (lf 9371909846634584522782) (lf 14027399365) (lf 14027399365)) (node (lf 1621353597059760200) (lf 1130504672680280102) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 114908697059469) (lf 900809545336029200) (lf 8781713142954398154832) (lf 114908697059469)) (node (lf 134702322573477) (lf 117657408552976) (lf 134702322573477) (lf 134702322573477)) (node (lf 123159329702032) (lf 8265060178308352278580) (lf 123159329702032) (lf 123159329702032)) (node (lf 16443547861) (lf 1044949473161969744) (lf 16443547861) (lf 16443547861))) (node (node (lf 87421443301511) (lf 954870333855924252) (lf 87421443301511) (lf 87421443301511)) (node (lf 499763) (lf 7896107267041817853976) (lf 499763) (lf 499763)) (node (lf 778323) (lf 7896161338824648720460) (lf 778323) (lf 778323)) (node (lf 9445881521099197104318) (lf 8781695088973470040072) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13221666949) (lf 3277113) (lf 135250937036836) (lf 13221666949)) (node (lf 1876133) (lf 954868679756480547) (lf 1876133) (lf 1876133)) (node (lf 46734412161093) (lf 9371954881531346681884) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 1130512368188047382) (lf 1925283) (lf 1925283))) (node (node (lf 112709673787531) (lf 3285391) (lf 1044949469739221040) (lf 112709673787531)) (node (lf 34637904994343) (lf 7822122127965194256400) (lf 34637904994343) (lf 34637904994343)) (node (lf 15772246155) (lf 7896026214343152943150) (lf 15772246155) (lf 15772246155)) (node (lf 7315742797) (lf 107762541953072) (lf 7315742797) (lf 7315742797))) (node (node (lf 7748434236364146507923) (lf 878288798956634136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424767508503) (lf 8264843990133075312664) (lf 65424767508503) (lf 65424767508503)) (node (lf 12544200348022960848916) (lf 9371810780636921724982) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577880247) (lf 1130538762373087342) (lf 16577880247) (lf 16577880247))) (node (node (lf 7896026205551489900678) (lf 918841536971112478) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 2056383) (lf 6420178592157042720796) (lf 2056383) (lf 2056383)) (node (lf 1728667) (lf 16845438984) (lf 1728667) (lf 1728667)) (node (lf 3350935) (lf 8707908114877520871436) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3260741) (lf 16509747248) (lf 13355786375)) (node (lf 11745419399) (lf 13690830915) (lf 11745419399) (lf 11745419399)) (node (lf 1630279) (lf 8264952079822667284510) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 13153894427) (lf 16443580645) (lf 16443580645))) (node (node (lf 25840603766799) (lf 3187075) (lf 8560181070686570725444) (lf 25840603766799)) (node (lf 1071961176664260774) (lf 7527055287578597376016) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 112713566560397) (lf 116559910174766) (lf 112713566560397) (lf 112713566560397)) (node (lf 139654017663150) (lf 1130512370469748792) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 99516339626131) (lf 918817891968114712) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925158) (lf 7379481339386699038744) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577650899) (lf 9371954895824997842998) (lf 16577650899) (lf 16577650899)) (node (lf 2023657) (lf 9127198728) (lf 2023657) (lf 2023657))) (node (node (lf 12416393365) (lf 918841538044854318) (lf 12416393365) (lf 12416393365)) (node (lf 1581245) (lf 95667980976156) (lf 1581245) (lf 1581245)) (node (lf 15101305037) (lf 891797947766325260) (lf 15101305037) (lf 15101305037)) (node (lf 3375377) (lf 8707908115977032499214) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204359) (lf 3440927) (lf 10066722838) (lf 1204359)) (node (lf 990895282651873428) (lf 1008905279020367907) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12819292335) (lf 9371765730346996776988) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457348688) (lf 1071941932995690510) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 9731907717) (lf 3359063) (lf 135253218738246) (lf 9731907717)) (node (lf 1044936279761125512) (lf 1008922877850550356) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57729796874249) (lf 112160789856286) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 2097403) (lf 6912794663) (lf 6912794663))) (node (node (lf 26939175854093) (lf 734170311808974864) (lf 1153035867104346182) (lf 26939175854093)) (node (lf 31339638579221) (lf 105562780467216) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510223433) (lf 7822284277342989189172) (lf 6510223433) (lf 6510223433)) (node (lf 16577880275) (lf 140754334285892) (lf 16577880275) (lf 16577880275))) (node (node (lf 30238650343447) (lf 810737553593761820) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639129) (lf 7896026202248525037592) (lf 12416639129) (lf 12416639129)) (node (lf 15101239449) (lf 9371864833728054919240) (lf 15101239449) (lf 15101239449)) (node (lf 2089087) (lf 1153029265873731592) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630618117) (lf 3244331) (lf 8560181045397803286550) (lf 4630618117)) (node (lf 352291) (lf 954863187500105782) (lf 352291) (lf 352291)) (node (lf 140750441922744) (lf 7896125283639350624284) (lf 140750441922744) (lf 140750441922744)) (node (lf 106994141370981130044981282) (lf 1071941933398343700) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624500363) (lf 3539297) (lf 17181868148) (lf 13624500363)) (node (lf 15906152589) (lf 7379382255796850196496) (lf 15906152589) (lf 15906152589)) (node (lf 13490495625) (lf 7379508373079091216430) (lf 13490495625) (lf 13490495625)) (node (lf 1908937) (lf 1130512369261789222) (lf 1908937) (lf 1908937))) (node (node (lf 936828446616682632) (lf 9664225296) (lf 8781713156148537688168) (lf 936828446616682632)) (node (lf 103915996881045) (lf 9371900831738748370960) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309199059) (lf 123157382692916) (lf 16309199059) (lf 16309199059)) (node (lf 1103514964915290292) (lf 1130534362313244752) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118209782161559) (lf 1144000075715338268) (lf 118209782161559) (lf 118209782161559)) (node (lf 516139) (lf 7896125281440327368728) (lf 516139) (lf 516139)) (node (lf 12765570287955020955674) (lf 9371909871923351961676) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 141304358772929) (lf 1153052355618258952) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1543577607) (lf 3522875) (lf 108862791794726) (lf 1543577607)) (node (lf 12148056197) (lf 1008911880586788928) (lf 12148056197) (lf 12148056197)) (node (lf 97926681115941660810297348) (lf 7379481342685233922078) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 1071941933532561430) (lf 1876069) (lf 1876069))) (node (node (lf 86321394720901) (lf 3482023) (lf 1062977062656868400) (lf 86321394720901)) (node (lf 25841409253391) (lf 6715326490739862650896) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162629) (lf 105564793733166) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726093) (lf 114359611818032) (lf 15906726093) (lf 15906726093))) (node (node (lf 46731190509587) (lf 810731500307120152) (lf 46731190509587) (lf 46731190509587)) (node (lf 93694038668630720082395158) (lf 6715326495137909162008) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14295802005) (lf 9371846809433940754486) (lf 14295802005) (lf 14295802005)) (node (lf 16577781975) (lf 78074452492296) (lf 16577781975) (lf 16577781975))) (node (node (lf 31337759301641) (lf 954852741804097566) (lf 31337759301641) (lf 31337759301641)) (node (lf 1400987) (lf 7379409283991684235292) (lf 1400987) (lf 1400987)) (node (lf 1810525) (lf 1130531058946473992) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 1153003977508569102) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208417415) (lf 3211591) (lf 114361557975096) (lf 11208417415)) (node (lf 100617059360903) (lf 963882483530252364) (lf 100617059360903) (lf 100617059360903)) (node (lf 127008023060679) (lf 7527091324072197799966) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676933) (lf 13288824902) (lf 15906676933) (lf 15906676933))) (node (node (lf 9961448974183116652550) (lf 3416479) (lf 1153030369411907652) (lf 9961448974183116652550)) (node (lf 8781505959233624260750) (lf 9371729694952907980816) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724033677) (lf 7896161322331974303790) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449976913) (lf 1130534360702631992) (lf 7449976913) (lf 7449976913))) (node (node (lf 99516339658901) (lf 954852741401444376) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653868811560468630) (lf 7895990173451506008088) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430036119) (lf 112163071557696) (lf 14430036119) (lf 14430036119)) (node (lf 17248985273) (lf 114358336749576) (lf 17248985273) (lf 17248985273))) (node (node (lf 253979) (lf 1008913530592428078) (lf 253979) (lf 253979)) (node (lf 1548445) (lf 9371729701549977747484) (lf 1548445) (lf 1548445)) (node (lf 14832738461) (lf 1071941932861472780) (lf 14832738461) (lf 14832738461)) (node (lf 3522833) (lf 91269397528596) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335435) (lf 3195173) (lf 114359276273686) (lf 1335435)) (node (lf 10551816850382935736334) (lf 1144013272338382900) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 17114325167) (lf 7822284264148849655836) (lf 17114325167) (lf 17114325167)) (node (lf 193520556818512) (lf 10403086356) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 110511187435657) (lf 3359067) (lf 130855843250256) (lf 110511187435657)) (node (lf 3154468875) (lf 1008923977362178134) (lf 3154468875) (lf 3154468875)) (node (lf 13490512069) (lf 9371864810638310735902) (lf 13490512069) (lf 13490512069)) (node (lf 16577847527) (lf 1130504672546062372) (lf 16577847527) (lf 16577847527))) (node (node (lf 44533509398543) (lf 711647910458277904) (lf 1153049061244076102) (lf 44533509398543)) (node (lf 64325255864357) (lf 7527172381168909221904) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085556937) (lf 7527172400960118521908) (lf 123709085556937) (lf 123709085556937)) (node (lf 7852679253) (lf 1130531063107223622) (lf 7852679253) (lf 7852679253))) (node (node (lf 47830836371475) (lf 878307490923020316) (lf 47830836371475) (lf 47830836371475)) (node (lf 12416622745) (lf 7527136356769936703512) (lf 12416622745) (lf 12416622745)) (node (lf 15101141145) (lf 139651399532616) (lf 15101141145) (lf 15101141145)) (node (lf 14093884494345342271550) (lf 8781541966586139164680) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 9463472261) (lf 3457327) (lf 8707908120375079010326) (lf 9463472261)) (node (lf 1400995) (lf 1008913531129298998) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 117658213859356) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 738675561106538518) (lf 1876163) (lf 1876163))) (node (node (lf 42333143932939) (lf 3260771) (lf 8707800042780114944038) (lf 42333143932939)) (node (lf 129753781928076) (lf 9371630615761105649680) (lf 129753781928076) (lf 129753781928076)) (node (lf 128107132035209) (lf 7896017207143898185774) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 1130531060959739942) (lf 16040960235) (lf 16040960235))) (node (node (lf 1204243) (lf 1008895936393117712) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759956) (lf 6641530511643681980440) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309182611) (lf 8265105214304626065460) (lf 16309182611) (lf 16309182611)) (node (lf 65427854778423) (lf 140754334384208) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 100615985488007) (lf 810734798842003486) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564861) (lf 117657945423896) (lf 1564861) (lf 1564861)) (node (lf 2056413) (lf 139652204838996) (lf 2056413) (lf 2056413)) (node (lf 3187075) (lf 107761535320076) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617368583) (lf 3440961) (lf 135251071254566) (lf 2617368583)) (node (lf 30239724199943) (lf 1144021520621748288) (lf 30239724199943) (lf 30239724199943)) (node (lf 125908377215173) (lf 7895990176750040891422) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258149) (lf 11006148635) (lf 7047258149) (lf 7047258149))) (node (node (lf 112710479126669) (lf 3342709) (lf 140753326932016) (lf 112710479126669)) (node (lf 91276186993368266130636814) (lf 86871082516496) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344827939109294114947140) (lf 7527172397661583638574) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449960495) (lf 138004547862576) (lf 7449960495) (lf 7449960495))) (node (node (lf 46732801155093) (lf 819738699561877528) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107957927) (lf 86871619387416) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 9371864823832450269238) (lf 1761367) (lf 1761367)) (node (lf 140204310323415) (lf 7231790284410349322248) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1261038683667218452) (lf 1144003926154002462) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1548349) (lf 7895918118056491204636) (lf 1548349) (lf 1548349)) (node (lf 6510321693) (lf 698139315498287116) (lf 6510321693) (lf 6510321693)) (node (lf 3293449) (lf 107761669537806) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122313) (lf 3375433) (lf 17181376568) (lf 1122313)) (node (lf 11208532105) (lf 14227767363) (lf 11208532105) (lf 11208532105)) (node (lf 8486466154191170060422) (lf 9371765731446508404766) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15369543845) (lf 15570108443) (lf 15369543845) (lf 15369543845))) (node (node (lf 96216999387271) (lf 3539325) (lf 9076734940747651481668) (lf 96216999387271)) (node (lf 4362477585) (lf 7527082309176361648144) (lf 4362477585) (lf 4362477585)) (node (lf 8707854109071898132676) (lf 9371909855430677545006) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449747505) (lf 1130512371275055172) (lf 7449747505) (lf 7449747505))) (node (node (lf 117110136316053) (lf 1008889885857439768) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737953558553) (lf 7084360455804573614104) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804116066455) (lf 9371864829330008408128) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105577) (lf 135249057988616) (lf 2105577) (lf 2105577))) (node (node (lf 1269907) (lf 864790095440904244) (lf 1269907) (lf 1269907)) (node (lf 4362592287) (lf 7527082315773431414812) (lf 4362592287) (lf 4362592287)) (node (lf 8523620447) (lf 1130485979371716622) (lf 8523620447) (lf 8523620447)) (node (lf 3277079) (lf 108861583835156) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391773) (lf 134150351650836) (lf 77978150488493595035746308)) (node (lf 10478020865789331144716) (lf 900827139937992756) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4228243487) (lf 7084369465202851627036) (lf 4228243487) (lf 4228243487)) (node (lf 15101321431) (lf 85221681004558) (lf 15101321431) (lf 15101321431))) (node (node (lf 9740205143286557491204) (lf 3440973) (lf 130855037943876) (lf 9740205143286557491204)) (node (lf 12416491657) (lf 15033983072) (lf 12416491657) (lf 12416491657)) (node (lf 40136939708425) (lf 9371810767442782191646) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274567) (lf 16846274670) (lf 7047274567) (lf 7047274567))) (node (node (lf 711647915559436422) (lf 3473791) (lf 1153049061109858372) (lf 711647915559436422)) (node (lf 12148170899) (lf 7527091316375616405520) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898083468) (lf 100067638165556) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657385143260282928) (lf 1130533261996294212) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 6641530511650192507012) (lf 1143997876692082712) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107974297) (lf 8264952076524132401176) (lf 101717107974297) (lf 101717107974297)) (node (lf 14430150809) (lf 7896161332227578953792) (lf 14430150809) (lf 14430150809)) (node (lf 2089211) (lf 8560117987306438590472) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1089541) (lf 3162407) (lf 17181098006) (lf 1089541)) (node (lf 855771350710796430) (lf 878307492667850806) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1441187619047702584) (lf 109961632350236) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101305041) (lf 1130504671472320532) (lf 15101305041) (lf 15101305041))) (node (node (lf 2885787659) (lf 3318163) (lf 135255500439656) (lf 2885787659)) (node (lf 1925291) (lf 1144037463741677664) (lf 1925291) (lf 1925291)) (node (lf 114912455614601) (lf 8265096195010743402526) (lf 114912455614601) (lf 114912455614601)) (node (lf 15503777959) (lf 1130537657895387172) (lf 15503777959) (lf 15503777959))) (node (node (lf 10035389090457605750796) (lf 819744752043212816) (lf 8781695128555888640080) (lf 10035389090457605750796)) (node (lf 101716973740197) (lf 8265060158517142978576) (lf 101716973740197) (lf 101716973740197)) (node (lf 1008921229187940496) (lf 112162266251316) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 13724904574675183108148) (lf 1107994370387132486) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 84023517546404981246148614) (lf 10469531676) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12953526425) (lf 9371810764144247308312) (lf 12953526425) (lf 12953526425)) (node (lf 761939) (lf 117661435084876) (lf 761939) (lf 761939)) (node (lf 9445881521099734106334) (lf 9076734907762302648328) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11074117765) (lf 3359031) (lf 114360215797796) (lf 11074117765)) (node (lf 10773348927598900822020) (lf 12886237248) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663171) (lf 9371900838335818137628) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 882790749182656534) (lf 1892515) (lf 1892515))) (node (node (lf 9887797112474236461060) (lf 3260777) (lf 140749836845104) (lf 9887797112474236461060)) (node (lf 26941189349415) (lf 7084252365015470014480) (lf 26941189349415) (lf 26941189349415)) (node (lf 12175328511995280900106) (lf 7527091332868290822190) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 9224444023324234301610) (lf 1130538757541249062) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14161191059) (lf 702645109250031640) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796967) (lf 85772107743256) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327672045637) (lf 7822284278442500816950) (lf 64327672045637) (lf 64327672045637)) (node (lf 13798732086115580952630) (lf 1130534364192292972) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 7895918115861830975622) (lf 878307491057238046) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564851) (lf 8265105198911463276568) (lf 1564851) (lf 1564851)) (node (lf 1826971) (lf 9371954912317672259668) (lf 1826971) (lf 1826971)) (node (lf 3293443) (lf 135249326424076) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9597689991) (lf 3178821) (lf 13959299120) (lf 9597689991)) (node (lf 10847144907794593103878) (lf 13423370312) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412634141899923931268) (lf 7527082316872943042590) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564517) (lf 2056240) (lf 7852564517) (lf 7852564517))) (node (node (lf 13758603405) (lf 3309943) (lf 8560226100085774745656) (lf 13758603405)) (node (lf 131403384971431) (lf 6715398548333900709904) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912724082885) (lf 7896125293534955274286) (lf 114912724082885) (lf 114912724082885)) (node (lf 139654017663206) (lf 138005219033136) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 86321931657363) (lf 900803493190197272) (lf 86321931657363) (lf 86321931657363)) (node (lf 135801968418967) (lf 6641611576436974796824) (lf 135801968418967) (lf 135801968418967)) (node (lf 12618104422856248672278) (lf 8265096208204882935862) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249001705) (lf 7231799291609604079624) (lf 17249001705) (lf 17249001705))) (node (node (lf 10268893321) (lf 864786796906020910) (lf 10268893321) (lf 10268893321)) (node (lf 499765) (lf 7084333436405832597532) (lf 499765) (lf 499765)) (node (lf 6241755165) (lf 85221546786828) (lf 6241755165) (lf 6241755165)) (node (lf 3293453) (lf 135249460641806) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335429) (lf 3522845) (lf 1153035863748902932) (lf 1335429)) (node (lf 121506572181645) (lf 954862087988478004) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575599) (lf 7822239228152575868956) (lf 12953575599) (lf 12953575599)) (node (lf 14967038111) (lf 936833944174329870) (lf 14967038111) (lf 14967038111))) (node (node (lf 10268778631) (lf 3391829) (lf 127556637229126) (lf 10268778631)) (node (lf 101166211170440) (lf 963886874261880899) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729796874309) (lf 7896107270340352737310) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927719) (lf 16510050422) (lf 7449927719) (lf 7449927719))) (node (node (lf 783713206178758790) (lf 112163272884259) (lf 8707800060372300988486) (lf 783713206178758790)) (node (lf 16308920467) (lf 9371765723749927010320) (lf 16308920467) (lf 16308920467)) (node (lf 6510223437) (lf 9371765743541136310324) (lf 6510223437) (lf 6510223437)) (node (lf 7718199347) (lf 1130537660042870852) (lf 7718199347) (lf 7718199347))) (node (node (lf 7822230220957885309060) (lf 878288799225069596) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953526455) (lf 7527091320773662916632) (lf 12953526455) (lf 12953526455)) (node (lf 1761433) (lf 9371909865326282195008) (lf 1761433) (lf 1761433)) (node (lf 208914994790460) (lf 8707745983091911983112) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 4630585349) (lf 3309863) (lf 7674728322658879438870) (lf 4630585349)) (node (lf 8191210140077751713934) (lf 12214255651) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115624304824) (lf 9371846795140289593372) (lf 106115624304824) (lf 106115624304824)) (node (lf 1153045214564942032) (lf 936833944576983060) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 13624254603) (lf 3473761) (lf 135255903092846) (lf 13624254603)) (node (lf 15906201741) (lf 6641512492847125954576) (lf 15906201741) (lf 15906201741)) (node (lf 128107132035269) (lf 9371954882630858309662) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908967) (lf 882796796832153638) (lf 1908967) (lf 1908967))) (node (node (lf 114908697059465) (lf 900827137522073616) (lf 1153051260938453072) (lf 114908697059465)) (node (lf 103916265447589) (lf 123154966773776) (lf 103916265447589) (lf 103916265447589)) (node (lf 1008921229187940496) (lf 9371864822732938641460) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16443547829) (lf 1130531063778312272) (lf 16443547829) (lf 16443547829))) (node (node (lf 100615985504407) (lf 963877533110681628) (lf 100615985504407) (lf 100615985504407)) (node (lf 499755) (lf 9371846792941266337816) (lf 499755) (lf 499755)) (node (lf 778315) (lf 8265096220299510841420) (lf 778315) (lf 778315)) (node (lf 9408965512754617893054) (lf 9076842994153359736840) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221798021) (lf 3359035) (lf 17181212708) (lf 13221798021)) (node (lf 12148056197) (lf 954868685058244672) (lf 12148056197) (lf 12148056197)) (node (lf 55531042086981) (lf 6641611579735509680158) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990851) (lf 936833944711200790) (lf 1990851) (lf 1990851))) (node (node (lf 10537246859) (lf 3375473) (lf 1062963868517138480) (lf 10537246859)) (node (lf 26941189316623) (lf 9371648630159615164432) (lf 26941189316623) (lf 26941189316623)) (node (lf 1053954476615417994) (lf 8264961095818015064110) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 893029) (lf 138001863180336) (lf 893029) (lf 893029))) (node (node (lf 1220629) (lf 783709901133471768) (lf 1220629) (lf 1220629)) (node (lf 65424633258007) (lf 9371648634557661675544) (lf 65424633258007) (lf 65424633258007)) (node (lf 12544308438262509879316) (lf 109963377180726) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17114783975) (lf 140754334629998) (lf 17114783975) (lf 17114783975))) (node (node (lf 1253401) (lf 10940039198) (lf 1253401) (lf 1253401)) (node (lf 1466539) (lf 6641539521041959993372) (lf 1466539) (lf 1466539)) (node (lf 2056395) (lf 882790748243132424) (lf 2056395) (lf 2056395)) (node (lf 3416479) (lf 1153049057351761932) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10134610055) (lf 3293509) (lf 2097200) (lf 10134610055)) (node (lf 15503581351) (lf 13691805772) (lf 15503581351) (lf 15503581351)) (node (lf 56630687883271) (lf 9371756724247253647390) (lf 56630687883271) (lf 56630687883271)) (node (lf 15638241477) (lf 13154607172) (lf 15638241477) (lf 15638241477))) (node (node (lf 25840603750411) (lf 3219847) (lf 8707755023276515573828) (lf 25840603750411)) (node (lf 1071952929991475342) (lf 95667175669776) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130305886871693) (lf 117659421818926) (lf 130305886871693) (lf 130305886871693)) (node (lf 139654017630382) (lf 1130517868027969592) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 117108525670547) (lf 918841536568459288) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925142) (lf 7527055291976643887128) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430134423) (lf 7527172407557188288576) (lf 14430134423) (lf 14430134423)) (node (lf 2023609) (lf 101164197019656) (lf 2023609) (lf 2023609))) (node (node (lf 12416393353) (lf 11677491246) (lf 12416393353) (lf 12416393353)) (node (lf 12953559197) (lf 7822203199355556839452) (lf 12953559197) (lf 12953559197)) (node (lf 15101304989) (lf 1130512367516958732) (lf 15101304989) (lf 15101304989)) (node (lf 3408145) (lf 1153049057485979662) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335431) (lf 3490079) (lf 101165136543766) (lf 1335431)) (node (lf 990895282651873420) (lf 1008905283517022260) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819292319) (lf 7379562406379015110684) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457348688) (lf 1130534357884059662) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 10268778629) (lf 3408215) (lf 17181491270) (lf 10268778629)) (node (lf 127555698213000) (lf 1144030864524427348) (lf 127555698213000) (lf 127555698213000)) (node (lf 12101424440460528091144) (lf 7822338308443889827870) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16040927463) (lf 747687708499165220) (lf 16040927463) (lf 16040927463))) (node (node (lf 44531361898509) (lf 878285499884830736) (lf 8707908146763358076998) (lf 44531361898509)) (node (lf 64325255864371) (lf 7822284257551779889168) (lf 64325255864371) (lf 64325255864371)) (node (lf 53331750363153) (lf 7896071253637961613364) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880243) (lf 936857584546742342) (lf 16577880243) (lf 16577880243))) (node (node (lf 47830836387863) (lf 819744752848519196) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953526453) (lf 8264961083723387158552) (lf 12953526453) (lf 12953526453)) (node (lf 1745097) (lf 116561655005256) (lf 1745097) (lf 1745097)) (node (lf 1720444884563640414) (lf 7674737322161552801800) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 2483200005) (lf 3309867) (lf 8560226081394077073430) (lf 2483200005)) (node (lf 417827) (lf 954863182198366262) (lf 417827) (lf 417827)) (node (lf 140750441906360) (lf 8265060165114212745244) (lf 140750441906360) (lf 140750441906360)) (node (lf 1892581) (lf 1130537656821645332) (lf 1892581) (lf 1892581))) (node (node (lf 7453250302387237781643) (lf 3162467) (lf 17181884534) (lf 7453250302387237781643)) (node (lf 15906349197) (lf 7526956208386795044880) (lf 15906349197) (lf 15906349197)) (node (lf 128106595131529) (lf 7527082325669036064814) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449976939) (lf 936839992360697894) (lf 7449976939) (lf 7449976939))) (node (node (lf 114358941237388) (lf 13087408144) (lf 1153051262549065832) (lf 114358941237388)) (node (lf 134702859460773) (lf 9371954874934276915216) (lf 134702859460773) (lf 134702859460773)) (node (lf 14295916691) (lf 139650057355316) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 1130537660848177232) (lf 2023543) (lf 2023543))) (node (node (lf 100615985488019) (lf 1144021518205829148) (lf 100615985488019) (lf 100615985488019)) (node (lf 516123) (lf 8265060162915189489688) (lf 516123) (lf 516123)) (node (lf 1827037) (lf 9371954907919625748556) (lf 1827037) (lf 1827037)) (node (lf 17248821441) (lf 1153056753664835592) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 114360350015526) (lf 2617319431)) (node (lf 15369412773) (lf 1008911876090257472) (lf 15369412773) (lf 15369412773)) (node (lf 97926681115943859833552900) (lf 7527055295275178770462) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 1130534358420930582) (lf 7315726437) (lf 7315726437))) (node (node (lf 9731940485) (lf 3195253) (lf 1071984262045827120) (lf 9731940485)) (node (lf 61026049810471) (lf 7084261372214724771856) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535388872717) (lf 7822284274044454305838) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676941) (lf 138002668585008) (lf 15906676941) (lf 15906676941))) (node (node (lf 15944596496389) (lf 878300893584719896) (lf 15944596496389) (lf 15944596496389)) (node (lf 93696104730989123407855654) (lf 7084261376612771282968) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16443416725) (lf 112162400469046) (lf 16443416725) (lf 16443416725)) (node (lf 16577781943) (lf 81372987424776) (lf 16577781943) (lf 16577781943))) (node (node (lf 31337759285257) (lf 954849988058832926) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056363) (lf 7526983236581629083676) (lf 2056363) (lf 2056363)) (node (lf 6510321749) (lf 1071941932593037320) (lf 6510321749) (lf 6510321749)) (node (lf 3547567) (lf 91268994875406) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355901063) (lf 3227975) (lf 127555697705016) (lf 13355901063)) (node (lf 127005875364007) (lf 1008918473160097859) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575462789314) (lf 100066161770526) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906676901) (lf 16845946950) (lf 15906676901) (lf 15906676901))) (node (node (lf 87420906365067) (lf 3441021) (lf 8560226106682844512324) (lf 87420906365067)) (node (lf 35737416622097) (lf 6715425569931664982032) (lf 35737416622097) (lf 35737416622097)) (node (lf 130306155323533) (lf 8265096203806836424750) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976881) (lf 1130537659237564472) (lf 7449976881) (lf 7449976881))) (node (node (lf 117108525703317) (lf 954870333587488792) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515577) (lf 8264925054926368129048) (lf 1515577) (lf 1515577)) (node (lf 16577650839) (lf 7822338327135587500096) (lf 16577650839) (lf 16577650839)) (node (lf 2007273) (lf 127552476479496) (lf 2007273) (lf 2007273))) (node (node (lf 221203) (lf 1144021519413788718) (lf 221203) (lf 221203)) (node (lf 1564735) (lf 6715425576528734748700) (lf 1564735) (lf 1564735)) (node (lf 1008927826794610844) (lf 1107970729880502284) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3522835) (lf 9932505108) (lf 3522835) (lf 3522835))))) (node (node (node (node (lf 1597579) (lf 3227941) (lf 127553416003606) (lf 1597579)) (node (lf 10551960965571011592206) (lf 1144013269854871604) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114325151) (lf 7896071240443822080028) (lf 17114325151) (lf 17114325151)) (node (lf 193520556802128) (lf 738675560972320788) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 13490069641) (lf 3391835) (lf 134154378182736) (lf 13490069641)) (node (lf 7181033515) (lf 1144031964036055126) (lf 7181033515) (lf 7181033515)) (node (lf 128106595147973) (lf 116558836432926) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 882795697320525860) (lf 16040911047) (lf 16040911047))) (node (node (lf 26939175837705) (lf 878288798419763216) (lf 1153051260267364422) (lf 26939175837705)) (node (lf 64325255864341) (lf 109960827043856) (lf 64325255864341) (lf 64325255864341)) (node (lf 114912724066449) (lf 109963242962996) (lf 114912724066449) (lf 114912724066449)) (node (lf 7852679221) (lf 1130533262130511942) (lf 7852679221) (lf 7852679221))) (node (node (lf 30238650327047) (lf 900827138327379996) (lf 30238650327047) (lf 30238650327047)) (node (lf 1515701) (lf 105563317338136) (lf 1515701) (lf 1515701)) (node (lf 1843353) (lf 9371900862525073948744) (lf 1843353) (lf 1843353)) (node (lf 141304358953199) (lf 1153030365385375752) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 10000343173) (lf 3195187) (lf 11006246948) (lf 10000343173)) (node (lf 1466531) (lf 1144014369366499382) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 123155772080156) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 1130494776001740822) (lf 1876131) (lf 1876131))) (node (node (lf 15944059559941) (lf 3309923) (lf 1153035864956862502) (lf 15944059559941)) (node (lf 129754989936780) (lf 5829873768000938803216) (lf 129754989936780) (lf 129754989936780)) (node (lf 8560226109437932765320) (lf 8264952088618760306734) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726091) (lf 1130533259983028262) (lf 15906726091) (lf 15906726091))) (node (node (lf 1543675923) (lf 1008913528579162128) (lf 1543675923) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 6715317487938654404632) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8929188018558074372242) (lf 9371909858729212428340) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13798732086116386390102) (lf 1130533264412213352) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 118208171532423) (lf 878300893987373086) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548467) (lf 123155503644696) (lf 1548467) (lf 1548467)) (node (lf 1810587) (lf 123159664394326) (lf 1810587) (lf 1810587)) (node (lf 3195139) (lf 108861046964236) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764852231) (lf 3473729) (lf 17181229094) (lf 4764852231)) (node (lf 56628540203047) (lf 918844288233209928) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377247941) (lf 8264925058224903012382) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852630117) (lf 11007123492) (lf 7852630117) (lf 7852630117))) (node (node (lf 13758505101) (lf 3162487) (lf 140753461166128) (lf 13758505101)) (node (lf 91277957943850287122169894) (lf 7822131135164449013776) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344237589254090412032012) (lf 109962840309806) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449927727) (lf 130852286480432) (lf 7449927727) (lf 7449927727))) (node (node (lf 29139004465157) (lf 878301993096364056) (lf 29139004465157) (lf 29139004465157)) (node (lf 101717107957911) (lf 7822131139562495524888) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426781003799) (lf 116560447045686) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204310192311) (lf 7305577260705321746440) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1261038683667218440) (lf 1144001175226966046) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 4362575925) (lf 8264852999531353325596) (lf 4362575925) (lf 4362575925)) (node (lf 6241820749) (lf 698140415009931276) (lf 6241820749) (lf 6241820749)) (node (lf 3326217) (lf 108861181181966) (lf 3326217) (lf 3326217)))) (node (node (node (lf 40133852274697) (lf 3457353) (lf 108864805060676) (lf 40133852274697)) (node (lf 15637733541) (lf 14228676692) (lf 15637733541) (lf 15637733541)) (node (lf 1035945575395639430) (lf 7527136360068471586846) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9003074085041038983332) (lf 15570526312) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 96217938927759) (lf 3359103) (lf 1153035866970128452) (lf 96217938927759)) (node (lf 1466419) (lf 98965710602256) (lf 1466419) (lf 1466419)) (node (lf 8117504253868195217548) (lf 9371954891426951331886) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315726417) (lf 936856485035114564) (lf 7315726417) (lf 7315726417))) (node (node (lf 99516339626117) (lf 1008889885857701912) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953542169) (lf 7379508360984463310872) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798001593970114710) (lf 116561118134336) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248886969) (lf 17180983304) (lf 17248886969) (lf 17248886969))) (node (node (lf 1269899) (lf 864790088998453300) (lf 1269899) (lf 1269899)) (node (lf 8523358271) (lf 98966515908636) (lf 8523358271) (lf 8523358271)) (node (lf 6510338079) (lf 10403037198) (lf 6510338079) (lf 6510338079)) (node (lf 3326231) (lf 114359142055956) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 1106053) (lf 3440925) (lf 135249863294996) (lf 1106053)) (node (lf 10478164998020038606868) (lf 12080930868) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8523341871) (lf 7379517370382741323804) (lf 8523341871) (lf 8523341871)) (node (lf 17114603743) (lf 882790748645785614) (lf 17114603743) (lf 17114603743))) (node (node (lf 9740205143287027277830) (lf 3457357) (lf 135253084520516) (lf 9740205143287027277830)) (node (lf 15637880997) (lf 17046683715) (lf 15637880997) (lf 15637880997)) (node (lf 57729796874311) (lf 7527172388865490616350) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274535) (lf 16375513115) (lf 7047274535) (lf 7047274535))) (node (node (lf 783705509597364358) (lf 3506559) (lf 1153052359644790852) (lf 783705509597364358)) (node (lf 16308936883) (lf 100065222246416) (lf 16308936883) (lf 16308936883)) (node (lf 1712209) (lf 7822239241346715402292) (lf 1712209) (lf 1712209)) (node (lf 1657385142991847472) (lf 1071964473856475204) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 7822122132367603810436) (lf 1144021517937393688) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416639157) (lf 9371756720948718764056) (lf 12416639157) (lf 12416639157)) (node (lf 1843415) (lf 8265096213702441074752) (lf 1843415) (lf 1843415)) (node (lf 2056435) (lf 7305793433487435923464) (lf 2056435) (lf 2056435)))) (node (node (node (lf 872488965) (lf 3211559) (lf 140747555078166) (lf 872488965)) (node (lf 999886538786652302) (lf 900819985864613942) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1441187619047702576) (lf 7822320292945868685340) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 17248821469) (lf 882790749048438804) (lf 17248821469) (lf 17248821469))) (node (node (lf 2885804043) (lf 3375457) (lf 17181769832) (lf 2885804043)) (node (lf 11745452171) (lf 5756068777307456864272) (lf 11745452171) (lf 11745452171)) (node (lf 13490512009) (lf 9371900839435329765406) (lf 13490512009) (lf 13490512009)) (node (lf 9076870068535266164902) (lf 91269867372582) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10035389090457605750792) (lf 864770297587589136) (lf 9076843033735778336848) (lf 10035389090457605750792)) (node (lf 101716973740181) (lf 9371864802941729341456) (lf 101716973740181) (lf 101716973740181)) (node (lf 114912656949392) (lf 7822338320538517733428) (lf 114912656949392) (lf 114912656949392)) (node (lf 16443662549) (lf 140750777180230) (lf 16443662549) (lf 16443662549))) (node (node (lf 87421443301523) (lf 13087506460) (lf 87421443301523) (lf 87421443301523)) (node (lf 1515673) (lf 109961363914776) (lf 1515673) (lf 1515673)) (node (lf 761931) (lf 123158993305676) (lf 761931) (lf 761931)) (node (lf 9445881521099734106302) (lf 1153035862943596552) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 13221601413) (lf 3424567) (lf 127554355527716) (lf 13221601413)) (node (lf 1482917) (lf 12885450816) (lf 1482917) (lf 1482917)) (node (lf 1728707) (lf 8265105201110486532124) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 1130511268676403222) (lf 1990891) (lf 1990891))) (node (node (lf 86321394720907) (lf 3309929) (lf 140750642249776) (lf 86321394720907)) (node (lf 26941189349391) (lf 7526974222785304559632) (lf 26941189349391) (lf 26941189349391)) (node (lf 15772262603) (lf 100067235512366) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 140754334040102) (lf 1941613) (lf 1941613))) (node (node (lf 12013723795) (lf 878287699444989976) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 7822122132363240767512) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135043605) (lf 7896071254737473241142) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783987) (lf 1130537662727225452) (lf 17114783987) (lf 17114783987))) (node (node (lf 7896026205551489900690) (lf 900806791725080606) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564843) (lf 9371909843336049639448) (lf 1564843) (lf 1564843)) (node (lf 1728715) (lf 9371954913417183887446) (lf 1728715) (lf 1728715)) (node (lf 3318163) (lf 17181016076) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134560903) (lf 3195205) (lf 15570108464) (lf 10134560903)) (node (lf 10847144912192639614982) (lf 954873077803057219) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412670170696942895236) (lf 98966650126366) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 12349300792) (lf 6778560549) (lf 6778560549))) (node (node (lf 7526974222789667537028) (lf 3342711) (lf 1153052358839484472) (lf 7526974222789667537028)) (node (lf 131403384938639) (lf 7084333429808762830864) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323595) (lf 8265060175009817395246) (lf 130306155323595) (lf 130306155323595)) (node (lf 1144045712696983726) (lf 17181138992) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 99516071190675) (lf 900827138058944536) (lf 99516071190675) (lf 99516071190675)) (node (lf 135801968320663) (lf 6715398552731947221016) (lf 135801968320663) (lf 135801968320663)) (node (lf 12618104419007622332438) (lf 8265105215404137693238) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2105591) (lf 7674521149379438624776) (lf 2105591) (lf 2105591))) (node (node (lf 12416393367) (lf 900827139535339566) (lf 12416393367) (lf 12416393367)) (node (lf 499741) (lf 7379481341585722294300) (lf 499741) (lf 499741)) (node (lf 761885) (lf 882790748511567884) (lf 761885) (lf 761885)) (node (lf 3162383) (lf 17181032462) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1597573) (lf 3359007) (lf 8707908119275567382548) (lf 1597573)) (node (lf 846763051944411276) (lf 954870335466537012) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575583) (lf 7896026204447548293148) (lf 12953575583) (lf 12953575583)) (node (lf 17114587295) (lf 1130517865209397262) (lf 17114587295) (lf 17114587295))) (node (node (lf 13490004103) (lf 3424597) (lf 129755660517446) (lf 13490004103)) (node (lf 127555698213028) (lf 1008922875703066708) (lf 127555698213028) (lf 127555698213028)) (node (lf 44535120437257) (lf 8265042151815214858270) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798663) (lf 16846340214) (lf 7986798663) (lf 7986798663))) (node (node (lf 1187857) (lf 123158389325859) (lf 8781587036667273412678) (lf 1187857)) (node (lf 8929043885775664726162) (lf 7379562399781945344016) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750395921) (lf 7527136372163099492404) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443662547) (lf 1130538759554515012) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237015) (lf 783715955829489692) (lf 1237015) (lf 1237015)) (node (lf 12416639129) (lf 100065759117336) (lf 12416639129) (lf 12416639129)) (node (lf 15101239497) (lf 9371954901322555981888) (lf 15101239497) (lf 15101239497)) (node (lf 208914994659388) (lf 8781532959386884407304) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 1409392645) (lf 3326247) (lf 8560172038198548529174) (lf 1409392645)) (node (lf 303139) (lf 12214362166) (lf 303139) (lf 303139)) (node (lf 1153027620231151800) (lf 112160655638556) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 942183) (lf 1130517865612050452) (lf 942183) (lf 942183))) (node (node (lf 11476787339) (lf 3490145) (lf 17181818990) (lf 11476787339)) (node (lf 12684927117) (lf 6715299469142098378768) (lf 12684927117) (lf 12684927117)) (node (lf 114912455598217) (lf 6715425586424339398702) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241481) (lf 1130511269750145062) (lf 15638241481) (lf 15638241481))) (node (node (lf 114908697043081) (lf 918813493921341456) (lf 1153052360450097232) (lf 114908697043081)) (node (lf 101716973625493) (lf 139647641436176) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839167571) (lf 116560312827956) (lf 5839167571) (lf 5839167571)) (node (lf 16443416757) (lf 1130533262801600592) (lf 16443416757) (lf 16443416757))) (node (node (lf 118208171548823) (lf 1008913529384468508) (lf 118208171548823) (lf 118208171548823)) (node (lf 499739) (lf 112160387203096) (lf 499739) (lf 499739)) (node (lf 778267) (lf 9371900864724097204300) (lf 778267) (lf 778267)) (node (lf 17249067233) (lf 1153049057083326472) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1105927) (lf 3391803) (lf 11140464678) (lf 1105927)) (node (lf 15369412773) (lf 954870336271843392) (lf 15369412773) (lf 15369412773)) (node (lf 46734412128261) (lf 6715398556030482104350) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990819) (lf 1044920335768289302) (lf 1990819) (lf 1990819))) (node (node (lf 112710479093899) (lf 3408241) (lf 1071971067906097200) (lf 112710479093899)) (node (lf 61026184060967) (lf 6420178585559972954128) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679437) (lf 9371765740242601426990) (lf 1679437) (lf 1679437)) (node (lf 893005) (lf 108862053597232) (lf 893005) (lf 893005))) (node (node (lf 15944596496403) (lf 878297595049787416) (lf 15944596496403) (lf 15944596496403)) (node (lf 65425170161703) (lf 6420178589958019465240) (lf 65425170161703) (lf 65425170161703)) (node (lf 14295916741) (lf 7896107283534492270646) (lf 14295916741) (lf 14295916741)) (node (lf 17114783959) (lf 1130538762775740532) (lf 17114783959) (lf 17114783959))) (node (node (lf 13745439023113) (lf 10603749406) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466523) (lf 6715326497336932417564) (lf 1466523) (lf 1466523)) (node (lf 1663131) (lf 891797947497889800) (lf 1663131) (lf 1663131)) (node (lf 3449251) (lf 81373390077966) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208351879) (lf 3342661) (lf 107764488110136) (lf 11208351879)) (node (lf 12282290311) (lf 954875276826345539) (lf 12282290311) (lf 12282290311)) (node (lf 12027736542807803314182) (lf 7084369466302363254814) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638241445) (lf 16845930564) (lf 15638241445) (lf 15638241445))) (node (node (lf 25840603750407) (lf 3375485) (lf 8781541999571487998020) (lf 25840603750407)) (node (lf 1071961176664260750) (lf 7822203192758487072784) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510062301381) (lf 123156980039726) (lf 121510062301381) (lf 121510062301381)) (node (lf 1144045712696983726) (lf 1130531062167699512) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117110136283283) (lf 10201096216) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076626847213796245654) (lf 95667712540696) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967038151) (lf 109964048269376) (lf 14967038151) (lf 14967038151)) (node (lf 17248985321) (lf 107761266884616) (lf 17248985321) (lf 17248985321))) (node (node (lf 828746454143238280) (lf 13087653934) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548469) (lf 7895990175650529263644) (lf 1548469) (lf 1548469)) (node (lf 14832804045) (lf 936833944040112140) (lf 14832804045) (lf 14832804045)) (node (lf 3457297) (lf 1153052356020912142) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597575) (lf 3522847) (lf 107762206408726) (lf 1597575)) (node (lf 8117414155484147122316) (lf 1008905279020490804) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114325175) (lf 7527136358968959959068) (lf 17114325175) (lf 17114325175)) (node (lf 193520556818524) (lf 1130485979774369812) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 13490004101) (lf 3424599) (lf 127557308317776) (lf 13490004101)) (node (lf 127555698196616) (lf 1144030862041055299) (lf 127555698196616) (lf 127555698196616)) (node (lf 12101532530700077023240) (lf 7896125284738862252062) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15638257863) (lf 90170355744804) (lf 15638257863) (lf 15638257863))) (node (node (lf 26939175854089) (lf 734172510832263184) (lf 8781695123058330501190) (lf 26939175854089)) (node (lf 64324987412501) (lf 8265006115321614434320) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436416017) (lf 8265006135112823734324) (lf 5436416017) (lf 5436416017)) (node (lf 9224480056519836713138) (lf 1130517868967493702) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 47832447000599) (lf 878301993364799516) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115288703129) (lf 9371765728147973521432) (lf 106115288703129) (lf 106115288703129)) (node (lf 1745049) (lf 117661166649416) (lf 1745049) (lf 1745049)) (node (lf 1720444884563509310) (lf 8560181037701221892104) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 4630683653) (lf 3359023) (lf 8707800033984021921814) (lf 4630683653)) (node (lf 1351843) (lf 963877534855512118) (lf 1351843) (lf 1351843)) (node (lf 1597507) (lf 9371864809538799108124) (lf 1597507) (lf 1597507)) (node (lf 1925349) (lf 1130538756333289492) (lf 1925349) (lf 1925349))) (node (node (lf 1155085) (lf 3195235) (lf 1153022670682914852) (lf 1155085)) (node (lf 103365502861452) (lf 83572547584016) (lf 103365502861452) (lf 103365502861452)) (node (lf 15638077641) (lf 98967723868206) (lf 15638077641) (lf 15638077641)) (node (lf 7315742795) (lf 1130517866820010022) (lf 7315742795) (lf 7315742795))) (node (node (lf 114358941237384) (lf 954852740864573456) (lf 1153052362060709992) (lf 114358941237384)) (node (lf 6936804533563976614036) (lf 5829873772398985314328) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309215443) (lf 7896161325630509187124) (lf 16309215443) (lf 16309215443)) (node (lf 69826975260759) (lf 1107999867945271376) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 118208171532435) (lf 878297595452440606) (lf 118208171532435) (lf 118208171532435)) (node (lf 417835) (lf 9371864807339775852568) (lf 417835) (lf 417835)) (node (lf 1810643) (lf 117661971955796) (lf 1810643) (lf 1810643)) (node (lf 141304291655872) (lf 78074720927756) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 4764803079) (lf 3375425) (lf 127554489745446) (lf 4764803079)) (node (lf 15369281669) (lf 1008913531800387648) (lf 15369281669) (lf 15369281669)) (node (lf 117111747322053) (lf 95668115193886) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852597349) (lf 1130537656955863062) (lf 7852597349) (lf 7852597349))) (node (node (lf 112709673787525) (lf 3277173) (lf 140753058463792) (lf 112709673787525)) (node (lf 61026049810447) (lf 7379409277394614468624) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928820162573) (lf 7896071250339426730030) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307833233612) (lf 127553751547952) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 29139004497941) (lf 819738698689306648) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407855638) (lf 7379409281792660979736) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 7896125297933001785398) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577650871) (lf 6051198663690790535176) (lf 16577650871) (lf 16577650871))) (node (node (lf 10330428896601853558792) (lf 963857187447791646) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 2056347) (lf 86871887822876) (lf 2056347) (lf 2056347)) (node (lf 6510321741) (lf 140754333794312) (lf 6510321741) (lf 6510321741)) (node (lf 3178761) (lf 9529851918) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13356032135) (lf 3293511) (lf 130854232637496) (lf 13356032135)) (node (lf 8486322024707295297670) (lf 1008918479804039244) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 963880284776317062) (lf 7896026205547059920926) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443547845) (lf 13959913552) (lf 16443547845) (lf 16443547845))) (node (node (lf 96216999387275) (lf 3473789) (lf 8707800059272789360708) (lf 96216999387275)) (node (lf 4362477615) (lf 7084360451406527102992) (lf 4362477615) (lf 4362477615)) (node (lf 121509793800333) (lf 9371900848231422787630) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449944145) (lf 1130538758749208632) (lf 7449944145) (lf 7449944145))) (node (node (lf 99516071190661) (lf 963859940656201752) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953558581) (lf 9371729699350954491928) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116164759) (lf 7896125303430559924288) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443580601) (lf 129751499767816) (lf 16443580601) (lf 16443580601))) (node (node (lf 1286299) (lf 819754099167117364) (lf 1286299) (lf 1286299)) (node (lf 4362592311) (lf 7084360458003596869660) (lf 4362592311) (lf 4362592311)) (node (lf 1826911) (lf 698139315632504846) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 101165002326036) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335443) (lf 3260709) (lf 129752439291926) (lf 1335443)) (node (lf 10551960982613777399830) (lf 1144021519816441908) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581121) (lf 8265006121918684200988) (lf 1581121) (lf 1581121)) (node (lf 15101321425) (lf 1130493676355878932) (lf 15101321425) (lf 15101321425))) (node (node (lf 13490135177) (lf 3440987) (lf 135253889826896) (lf 13490135177)) (node (lf 10994736874783047434250) (lf 1144031966183538774) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 110514274869385) (lf 117658348077086) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911015) (lf 891802896575283236) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361882121) (lf 783705503086960656) (lf 1153052359779008582) (lf 44531361882121)) (node (lf 64324987297813) (lf 9371846788543219826704) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085556881) (lf 7822320306140008218676) (lf 123709085556881) (lf 123709085556881)) (node (lf 7852564565) (lf 1071965573368102982) (lf 7852564565) (lf 7852564565))) (node (node (lf 47830836371463) (lf 918820090991370268) (lf 47830836371463) (lf 47830836371463)) (node (lf 12416622745) (lf 7822284261949826400280) (lf 12416622745) (lf 12416622745)) (node (lf 1646745) (lf 9371909869724328706120) (lf 1646745) (lf 1646745)) (node (lf 141304358953151) (lf 8560226073697495678984) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 11074084997) (lf 3277107) (lf 101166076067876) (lf 11074084997)) (node (lf 1351717) (lf 1144021519950659638) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 139648446742556) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 85222217875478) (lf 1925351) (lf 1925351))) (node (node (lf 42333143965709) (lf 3342691) (lf 8707908129171172032550) (lf 42333143965709)) (node (lf 1062952877562298508) (lf 6420169578360718196752) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 1663051) (lf 9371756733043346669614) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 1071947981182058534) (lf 16040943819) (lf 16040943819))) (node (node (lf 82814444134824463330082835) (lf 1143993478645309456) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9002857884217955877012) (lf 7084252369413516525592) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1744981) (lf 9371954894725486215220) (lf 1744981) (lf 1744981)) (node (lf 13798732086116386390070) (lf 1071984265065775208) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 118209782210711) (lf 819741998096760862) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548459) (lf 139648178307096) (lf 1548459) (lf 1548459)) (node (lf 1827027) (lf 139652339056726) (lf 1827027) (lf 1827027)) (node (lf 3219847) (lf 114358605185036) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617434119) (lf 3506497) (lf 12348489776) (lf 2617434119)) (node (lf 56628003266567) (lf 13422362659) (lf 56628003266567) (lf 56628003266567)) (node (lf 117111747289221) (lf 9371729702649489375262) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693637) (lf 11141341222) (lf 7315693637) (lf 7315693637))) (node (node (lf 10537246853) (lf 3211639) (lf 7674728341350577111096) (lf 10537246853)) (node (lf 91277957880799342247591950) (lf 8264852992934283558928) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 100344827885064449117683724) (lf 8265042160611307880494) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8523735087) (lf 138004682096688) (lf 8523735087) (lf 8523735087))) (node (node (lf 46731190509573) (lf 864780748853870616) (lf 46731190509573) (lf 46731190509573)) (node (lf 105015777091751) (lf 7895918115857467949080) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426780905495) (lf 117659958689846) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372058511608756486326) (lf 8559955857719852957704) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 84122774184073) (lf 1144021518340046878) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575901) (lf 9371657643955939688476) (lf 4362575901) (lf 4362575901)) (node (lf 761941) (lf 10403020812) (lf 761941) (lf 761941)) (node (lf 3178765) (lf 114358739402766) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9739988966106397196292) (lf 3244363) (lf 114362363281476) (lf 9739988966106397196292)) (node (lf 12416508041) (lf 14362001475) (lf 12416508041) (lf 12416508041)) (node (lf 1646665) (lf 105563719991326) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 16846225512) (lf 1892455) (lf 1892455))) (node (node (lf 96217938911371) (lf 3383707) (lf 8707908145663846449220) (lf 96217938911371)) (node (lf 3691421747) (lf 7822230214356251344912) (lf 3691421747) (lf 3691421747)) (node (lf 8707800064226900869260) (lf 7084369478396991160372) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315726385) (lf 1130517868833275972) (lf 7315726385) (lf 7315726385))) (node (node (lf 117108525670533) (lf 1008913529116033048) (lf 117108525670533) (lf 117108525670533)) (node (lf 1405154423445291032) (lf 7527082313574408159256) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 15101255893) (lf 117660629778496) (lf 15101255893) (lf 15101255893)) (node (lf 2105529) (lf 140746615554056) (lf 2105529) (lf 2105529))) (node (node (lf 1286173) (lf 878307492533633076) (lf 1286173) (lf 1286173)) (node (lf 4228309039) (lf 7896017197248293535772) (lf 4228309039) (lf 4228309039)) (node (lf 8523604055) (lf 738675560569667598) (lf 8523604055) (lf 8523604055)) (node (lf 3408153) (lf 127553281785876) (lf 3408153) (lf 3408153)))))))
set_option maxRecDepth 524288 in
private def p36468 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x110c24f9236a54f01dc38845518cee154491c516588824592952c35125354a8e347855f08e11f6e45287da86e31a84035847a86df0dbc1e28370909308bc424529b84624a6a950c8290fd323843f4529f8016001c0e1529d800e071294dc68700be099a23ac44308e94a66118813d03a20d1c1339297834a20ac3fdc8cb0ff54a560388478a5271d3c3a881c6868309340c1833d86820ef419e41cb8ae211d20e3c1cb0026071a8fcc75123f14a46859904d063e4022947c3fb0bfa169a946c14103094a2e00c80cf22dd4a2634286aa84ef105420c8276a50f2d545a8837716a54a162098368a507193c01152818282071293fc377174549f628c85111b4d49ee3c2810a907720ec17052798d5621c646088eb10e211ba121c22f0062090a93bc141031543360558102a197433486786f12195460e0fc91830ba149d63518276a4e710348e75271874610ca937c90910a70ee44318852a4db0d5c935c903108f23a4423421583ee0852934c3a30859499e05580e6a4cb07f40fb80e6a4c714cc38b48d591da2352930c0ab0209497e3ce86e4a4bb08ec1518022a487015c921525b8692099a92cc40d0859495e16186e8a4ab1a4c237c43b08dd494e21d806308e1235e46588d6a4a30c0c1ec524f87820f4c15b524d8096061a925c2390d3e1942924c6eb0fad15b60a4856d0a79491e11b86509037020c40d88ed0fb1491637588c0a48710ec2378083248321c447587d6a47f0a84174523d9dea0c6471a523b8a9223d4447c8e9111d48e622084b3246f010423348f187f2108a3e6c8f10f9a48d64548616a4670f7c21252318bb21e2a228c43908a148be40c922d91d621c2915c22f048548a603380a0a44f0a3c14b826b0141487e3c3921ea44b10e432c848d08a1488e3f1881ca4431ba415083d8a43f1c3c2e848498632196c01a8244904b0dfc41288eb1091487690e812102263f7a90ecfb702363efa90dc141030d48660d7860d0459485e307841d0f55459e20a91668b4f169c30b52158bde115c27e521383e610040c9821ea42310443c287470f621ea28f8c3f923e1483e1f085d90bf2483630c85a7884e138e45788b110bd08a60fc822889bf137c2d384e2886b178c36788ce831b1f3c40941898312002c0c64433886a0eec21947bf8096118a3dec0050f7e1ef2905c6bf099911f603a847ca4131e143a387a90b7e1c5a903c619240b1e64901d151114d4806455880191d2200223ec4430af61a8423e51ff88361eb28fec66d08c147ee32d8242a3bf110c8ef51f9882e1e9a8fbc30b07b147d6181836aa3e7012c0c551f187c2109a8f7c019038947b60a081c88f5b1e143d6484b9196212a8f4c441046e013401148d9a3d21aaa3e3c7c711b147ae70a8e130ba147a68f288c2a3cf19ec0268464a3cb23b440d51e38946478634b91d4a3bf15cc250847a9047050c1ec47cb8f96208a05ac1fd016911de2218476a3ab110c23c51cb8d4a0baa388c44323a90cae19586790e221cca40bc24900451f5640b86190faa22ca407d1cb101d477636c82eea3b7229c30c51d98d761b928ebc78504ee1a7c35187aca3ab1a9423c51d3847209da8e8c141038544fe2f6913ea39f0a8417751cd87e6084a8e5c8ff114d05e60bf816d004505a60b481790045084e2f88212a393110c23e51c7913218628e2c3a12339470e22186a508f946e60fb91b8a38308e43528276a37f14c42ac47e391c21f8a435c16310d61fde46587f690cf23b443351bd914e224e47f8892a37720144544899a2b622a244bc8b111311f3e3e78896a37317cc1f68214a36f21b44528820a36b0fac8c751418be645028d9c2a123091e9e3c287a6a363219c47688c2a35f07e40fe8104a35b0bec17b8ae8919b233438251ab908623a447a51a98d361b928d3c2a105d5469615086d504960ae28d1c6410c8e1b928d0c6350c6e1b9247ec80b11f1234605b86c7231d233647e88ff11991f463e888d0a33f4544477519d87d610b28cdc3a1085946661cb9148a32f0dcc179c3cd05e546560708214a32708ec11e83d8a3230bec58e518f85420af28c6c4c90ba1462e0368104a2d70fdc8b55189a2ea10928c3c859100b23cc40247f1a2ea108a3e9c7d30fe120c61f782a1048e461427a82b88f771eec418829ea30b091c1f782b6845704041155183829208a2420c8f3108124b622284470ba124ae496892b004546062978564a2ff0bec213517d860645ee15083ef07b145e60f885e7040d45de0a681daa2eb456c42c517387e205cc215517187de091c15f516f842a08441f8818aa2db0b841db8356a2d70bfc1ab51698bce1e3a8b3c1f9035a08a28b2c67708cd1bb640c86eb91d62092085c6eb0c7e1bb2084c1090022042a482c909084621863ea8860916b1eec45a863290771e6448288d31075458e17088cd106f23fc41b51618282008a8afc1f9045545761268292919f1c143c888cf22b723cc478515983e60bec1fd84270442455e42b915591fe203a8a9c907102b22c440a515191fe23f28a7c0b70579453621683bd06d5452e1ca914987d210b28a3c3ef05714516213914391fa23fc42b514183ee039489fc3f30429202e3e9880a842707dc0ba8212885707dc109442988560ea4214513d83e2176c1ef82068c3b07cc2fe83fb043d186e30e85a30c3544ee1bd83f70851) (ReplayFast.packedGroup 6 0x21e63498063059e21e2965c69300c61bac9658264a6b70b9c9acc69f23a50b060a082c125014d5e20a836ca6ab0e2c21653538c2e20d4454487580ba1a2c1688874a6a30c0c19b534f8616498a9a6c9010f314d2e1548650a68707a49a153498c7e1b5a9a3c40f08614d163f380f0a68714fc0c35341882e0f6299fc1931abd4cf6402913ca6770efc10a435d86ba0722968c05f25a14ce69169254a66f107499ac60f22bd4cce32c86aaa6632304944416f82de052a6a7c6570d553236331845298e331c464681931a9d31c60cb819518e14cbe0cb8470a65b154c23347e98fd203ca995c041265319b423248ed859a23b2993c3ed08554c962078224a5630d1c9585323860a052a990c77b08654c7e67681a1198d1fa63f487c0a63b0e4c1b7531b8c12089a3dec13d005e028c3de45578aae459298cc06b08ed4c4e03588d2a60b183c11652fb899202d2750ce9f1d4217428cbc413232d4bce02d92f2a5931a1c13252b1a4aa4ac495d48eb80ba23aa43cc87924a94a8e3398464a5431ac43b587750e2e19428fdc41306d5475e0638022a32b10548b7c60922bd45ae34a91d891ff17b410848f38c0e1ebc2f5862c91db03cc950826491d7495434982cd10f321e4417826491d31fdc00248e38ede10ca470c6a508f5234e34b847a9197176c30b48c9925a4bea45fc1f722dd22f611c91d69177110498948b980e64c12458c05125e522be02a92b8914b018c96448a388764a8a450c22f23f5081e0f88206843707cc10d422183e6088244fc5f3232909061178240848b08bc122420983e20822105c1f1041508160f8820488ab10e422a486386ee45aa111c1f30445087e0f9821e843b07cc10e426184620982238c43b08e10996118826484c708c4131422b883208aa09fc863027d2036431880c8fe7218c3f9483d916220f2444c8b1115d215645888888f9321543e447c5914a1f1243bc8a510ed1f9645287e4910f234c443487d91a621f23f7c8d30fdd210e4748842906b23cc41a483391e620ca441c8f3110520fe47f883e908b23fc42247f591961fd244ec8cb11c5131647084c48f8723843e1430191da0c023f0c8ed0fc11ee647587b88d73232435c4633917e18ca44dc8bd0c6521fe45d863290a322e431945b3914616ca427c89f0b6520fe44d85b2907b22842d94835913a16ca262c87f09890ee642883b89067213c1dc4301907a0c023fac83f06010a7e41a829e8f8720cc14f413f8fea04fa002c7c300091f063e080048f731ee400247c58f8a00123e4c7c900094b560fb92d4a62f1a7423a468b80ba1a2a95dc06325754a56221929484ef08e413b52638f0e498a2b6c4470ad949560319254a43307e490c520b888a482a3dfc4410f7d4c56206919ca3fb11048fe51df80ea477a89fc1f7227d052e0fd814a8e2f1e1c38b47a58f0a1e923d4c7850f511eae3c287aa899b1114266420f83ee083a108c1f70421085e0fb821688c711042314469888211a2362c7890d8911ee221847a861f08f4187453d888e14f2113c1f9044d08b60fc822c844b07e4112516987ce45a2232c44108c911862208460a42f1e1490b51c180ee47028f3c44123cd4c4e2798464a6230f341e3836aa48b069c01142c181ea008a133c6870462491413342bb85760efc160530f893e4752986c0a301e54c2e03593098d3a47521b8c4a7088615c41b852c78ce64b1a8bec41322f94c160a09304a60f0c440c5482f90aa20ba982c36703914c0e264850086b70d6c1ec47fd8e16157c1a887fca603072400c8106a40f182c8ff48e58bf6481a3fec1a50e8623943fe5245a48a1aaa97fc009020d49e632c868524f14a2e2f9928a83971a840e5488d91e6223297ec23905254bee90f85d1029214f28e1c0772385114e21c8452a5f308c413352d184621a1c96852f78d0a11ba97ac111010549d6039823906ce49d2954c23125514bce34392b8a5e302b42e852ef823a020a976c6572511497e35d925ea5d71aec36b52e9a49201fa94cc05f253122de34b8479888601ac23c40038d121ad43a188df11ce23b442a88b70ffa18cc00181a4a5cf198c2a387248fcf23ac3f3529780ae073c09e83510abe4a5c95d44b18cda12c246dc82f0e4a215446d52e58c0e18b2258c5530961213647f884d07714ae611892b8a5c703940c352e18c8e1ba296fc1e9007a028296ec6b301414b6e2218697095211e296cc75706dd4b5e1f582b688cf1104233487581e61fa443a52d58be20842969c6370dd11fe647587f8a5a30d1c13352c78882011c963486d90ee21b43a140878462021a967c13d03494b36321864500454b2e1618106a3df47bc08252c988760d4495192bb25634ac443b52c789f2119227bc4f709d61742345c68b08dd496e3a3865091cb215447348dd91da22dc319486d914a23923e3c7c710d9022647588dc810f1a4492d4001810e000404452c5887200b422952c38d761ba28f6c1e123d94b0634a86e8a57f09a437444b1888212c23a2c80510211d0615483d88c5f1d143178740a57b08c4348835104cd12c602584b0a57708c43498266896312c423352b9859a099295bc41d256b183c114529b918e1aaa412c347063a209494d52b38aa6061a958c8a510594abe32a86aa8fbb1f7442a887908dd4ab634d875f0c8e1bba955d22d11814aa61678264a46f)) (q (ReplayFast.packedGroup 6 0x4a2432b8f0b0ee23c42741cdc91cc653246f08df3023a009ca494df383fa07ec8f48e631bce3a847418df29d431be47314e83805a3a826f0d4c91cc6372437c8e831bc237cc0158ea1a96237aca6194c69d07398c37c94c91b923a0c750805727563972741d4b11d051c463888290a987043c8d794c2a993398c3818e76a6b7009ca634ea18d52173c2e285bd0b963a849d586f900aa01440298f1f1d62382c724935b06c20a5aa63c685248553168d784a11cc60f4c1e083c9079e0bbca618ae91c021a948e988e123be15c41b68279056d530e08b811d1bb121d6051811310e9530635d924aa97f08dc11c828ea97b19cca5a54bb83f607e42b981c4a973094c15b528383f607f43269282a96f19cc25594b589e21192966c1fb03fa4b32a59c7cb0c6552c62509308a95f014c0e7807ea95b028c08980c2a9570f041e982bca95339cc2418e7ca94f11fc24993a31e313a660fe81f905ce043271dc1fb03f207340ea81cf1d3238ec1b081c2a94b17f4a3754a380aa1a32a50c053039e4b3aa4ac1fd03f25252a4fc14f0f89380670082d1059a3afa700c5cf0b8a16f42e58e01059e47aaa4ec1fd03f204348d782c3021e1a2aa4dd249010552661fd8424a92f04b48d75495825a040aa49c0570d0a196494d8082a92337cc37c8de4a91f09ac13691c8a91b17648c48790a9170fdc1a984252913211c42d54878f121afc2e85485847608e417454838bb646aaa40c1b7037a008aa3fc5fb03e2176c41a547d854e0bba27dc441088a13eaa3dc4150c1a06fc11454798bf217ec6c65477882a06b411241af8c1a06bc1145475882a06ec1125473a376185aa38d1bb0c311fce3f988b2a8df0884a36c80f0c2d43d629584fe9f3f43d47cf8485221551ae137836ea8d303a409a454d8a5e1532a33c173067950061df83bb04d65002a32c26b0519518e1c7826f0519518620d82f18e9e182c3d442ed85e20f1c176545f82ea4b52a20c3f128815176134836ea817502c3c854458eba5112a2dc26926220baaa2cc6070f5e515e20d87aaa8ab17b48b9545392061e5aa28c0db0421512620887b32891513e206919aa89b0e94a14544b81d62c72a1ac60308121ce4a1a544987d20e5c2175425a84a23d2a23c6df288551160d9836ca88710243018798a88305cc10753f5829a4fd2a1fc40b085950f62f18790a8771c4c29e54398e2a4ebaa1bc3e9085d50d60d0879b22a6088a972c7b325c9477607491dca8670e6421754318ea21ea2a17c3e9277150b60a6820ea8570efc1dd83bd04d20bac3ce836aa8530fb421751b981b646e2a13c10b226d5096447854ca8471f1444d542187fa1e5aa0fc52302714d562059354a83b0f94391878e8acb225c2b2541b848e0c1419b541581aa5052a0cc247066d505e36f8798a82b03240115413848e0a32a08c3030675503e2e08500a81b19cc233540b907a23e2a04c423280f45d43c853cda79a136a935d26b0f2d0c8e1f283230f1d50164238812a7ff0fcc9ff54038a6a052aa00c0fb05d14ffe2f693c8a7fb0f9c2f393fb8d8e1e429fcc17306754fde1238338a7af0fac9eb53f58e320cea9f9c17b06754fc60378022919b1b7c46653ef811a0a5a156c2ad07b20c3c9e1c63927854fb62888434a7d7222430953e9882210c63d88430919b23343cc53e788160e34216526f8e720bfc93753e588160e3421753d188324f429f1d15304414f863508474a357055c1034323a3560c8a9efc3cd0571082e05b820a8b5b16b427053dd830210aa9edd19f0f1d4f664478548a4df49bc3cd53d7881a10c29eac40d05dd4f4e39c8796a7a303f48b753cf874210ca3ffc7b524e1075e3ff81d6912f225c48353cd90aa23e29e5c4cd0ba14f2606c82148fff20143ff53c7856e4f1615286d6a787191c36b514988160e048a453c1831e1cd41b653bf84d20ba29dec5ed04294eee03a8476a773102c1c5842e8487199c121531389524c4a9dbc051022e01fa9dac20d0ba145860369160a7671a4c13253b18486047440d53af82860c3a9d6c06f26b54eae015811d10364e429d4c60d04514e9e9ad82e7037e04329d2c6070f514e8e0389308991b151c64653a18cf612ac45d539f8d0e1aaa9cec7d923ca2282970c64125c14e6e24d8466a70719ec9c145058cce14129ccc60d22bd4e5e44a8560a72b011c231532d89364cb29c9c117248515e62bc91c8a723196c121538f8cf60134234538d815a482a9c5c85908494e260139242a70f17440a2853ca70b122c94452f5804e014497a5383809a119a9c0c56f0ad217423fbc7f704894a6e3ed929aa6ff126445d537d8aa61efa9bdc667245512b633684ad1175155e02585569177011c45d52a98cca090a346c68d25514de634688aea6ef0c6c9bb44a38d2e128a920c68d004e044492053778cca0912362c4c70d894dd6181836c8fef1fdc0b153738d1a015408c924185b21a2e041924904c9128e251929481030144345924101014dc63dc87df018548a60f2922891db016c476536f80ca04a405592caa6db017c1a392f8a6d715cc98c48ed8146044c47653698606104c1b6536787de463a9b2c0dd09fd4d8e206914aa6c321bc3e58244a6bf0fac21688d9878e0af2424c8490cb623623fbc7f7103d4d760b983f1260f17cc21545058072114c122853f260d13fe27f85b90a09) (q (ReplayFast.packedGroup 6 0x1f6c04180011bce009c01481cd0976376a079c0f100f21f9c6e68e810d76025c036806f292e03cc7588e49254a3c92079c09700f201b4037804f04ce03cc01380830fae48b46ee87031d6a39344528f369bbb38fc4518ee29b9b025c037804f0586373478c8eb11bba4b226e6c097009e099c6e68df11d72009c349868a9b9b025c02782671b9a377496487031d4d377604b804f04ce20b43ed8083004e377a6e6cdef1d6a009ca4d92c88fcf3734795848b1e2903ce6f88ddd1bc637d424588a480f303c404b804f04ce3a0492780791e323b3c7058deb0146376497a87d70dd61f9c9798eb101e60b0c1688f1f1dcf1a7c9614dd989263c5423f8491298a3be203cc097009e099c03c848b0d0a4e24342848b1bb21f749b94ebf8cb2114203cc097009e001c1338e811dae37c470880271c26020c3eb86eb00f2393c0398eb910eb1a4c45740799d023b5c7088df1012e001c70988751e7e1aec133804f004e020c3eb922d249e19d4078801700f6063c45180791e861a7c9258ebf05861d1c3774ebf9d02001c709804f004e020c3eb87e72619384e48a84891e5524562458485296e3c02340c9151d9e3b5c76e8681248503c604b807b00ee03c41484de5893252f20f5ced709223b2a078c3c9012e01c41e9807705d201d4027826700f63a0414a80f11c4e39140f58edd1d963a9c7028ed71bca124492041eb83d63afc70986f91c213afe9b987d70dd63a5445893791e7d3a5675c86f91d7d391624c94c49c4f1aec34e86e883d73a0423f94c51bce3b9c74a84911d5a39140f588b11c4e20b43ed94ae9d2b3b9c6f38df11c9e3ae474a92cc9dcf38442488e0681e301ec04b8077052a01c403a804f000e099c77392b301e238442498e0c81e311fc03d8e812996124c6e88e4d1bde3ad4a06802701460b342a980f11c5a1f5ca5754cb9be2393c75c8e95004e4b3605180f10fae07aca578e30a56701c403a8077009e4acc6f88e4f1c223ae474a92cca567013c03b807500e21c0c7068e4d1bde3ad49b9802701460b349595373a5ea377a773c3c9012e01c41e9807705d201d47408ea71c0a3b5c6f28e3f1da6009c249937325ea3b743eb86bb0d3a1bac9528ee30dce1e7477354c9a38e1e42a62c4f123cd530e02584ba8f8f1f1c97354b589ea4992a55d1af0252025a98fc2d9263e315aa53c1fb03fa19243258022a92f1a6c3745495858652523fbc665063e1fdaa4ac6eb04c94b3601392f501464ace07887d6a5070b340e98347276e4924130481b83f607f411c8077004518c63338039103648aa0ccc055010503c611887e70dd6099413080f10c6206643dc459b8b36162423a4f11a59a4752783c6030441373624494a694bb001c0864a0580de0432495c5e707ce1e42494d1570849245676b848b1d9d23a60ac8cea897707ec0fb92b282c723a40b14267812e398c6ef8113023a37f40328dc8812f025c6e68a5d1cc6377c0898f10812f3734495809707a607ec1e081fd04ce52d4011426794ba373449584a5295652a404f809d097611fc1e983c1122a39b473e8e730cb20adc1e083c904f60a1472f842d1cce018c494837b04cd24aea558dcd14ba52a41e983c107923c1c15b824b0492091c369823705120a1496692830ca2110ca4a842d292607ec0fe892b140a2904733809906fa259aa4ad4ab1b9a2974a5483c107a60adc12492cd049608dc9418f070da6194422182850512398c1e4842d29260bec5204f11a92e37f2783cdcd1e0e297404985269e0f37341e983c11e0e0a2415b4f0783fa07eca618023259a52ac6e68a5d2952398c1e983c107920adc13d94c51e223ab4a6482eb292a3c1aa62c3d30792531475c83d307920bac79f9495859e27ba788c44307a60f24a6582eb292a38044f384831e21532e96694c987a60f24a62d49705d24b0aa61c3d3078252d611b82b6a95319cc02084af2969524ea548e6ca583121c2468ef89d2b38441668eb89bff3a541668dfea3d31aec9604a5d87820f4c15b8e7703fa07ec8f485cf0b7a13f411b8dcd007e008ca498e631bbe07f40fd8237007e008c8f48e6d024213542408931013a2972a49c4431ce54ba604192490d19497e02a92e90d1937366e69223a39639f20f5c1fb03ee012419781eb0309379e013802d1bcd472e3bd8e909bc3488c0614dd5870e0cea6e7c47f090a4c2478c4dcd87a607ec1e081fd1bc2375492f91cb08fe4c246e6849109163c2a6e6cdcf0906373292fcde107a607ec1e081fd1ba2472e8f482b69ba3374424884931df937466e8848d1b9937566f0847f1cc6472c6ea848b1e221aa43884dd59baa398a8e5cde11cc6472c6eac6f91ba9472e0fe81fb23d2398c2488e838df23c1a6f9c3d3079207f40fc810d23964a526f0ce631b9253246f08df3004e0474741925f2537531c788525f9d063724a6483d3079207f40fc84a1298a475435282eb021a04c2729ce131c66394c458813d039e3afc0d2834323a53c9e028805323be37e2788c6f91e3d3a0ea6481fd03f637848f48e831e1637247318df3023a009ca558f1129623c9c33f869f1d620154a4e80831c161f5c37588b09e4f196435d86e924be3c94341929b004e4bd40418e0b00aa0b9c7584f11a9623c9a785d4b11df13a0e6e48e63299237846f9811d004e07f40fd91e900ae020c3ed88c71d06) (ReplayFast.packedGroup 6 0x1b5a079c06d021901e6333807881e3199c01c85bc80030d84000806b094e03c4788408f81ba1b5a027c0a103da0a3a000c0011b92488c0478e8101e203cc0278097258e099c0fd81fd14c229940114267a5823c542418efc809f03cc911808f08d2013c3818f14809f01946fe808f244603cc234806900ce013c0788e8103ee07f434085cf0116099c08d92c701ce0acc77e84cf208a196403c468188763a0424184871dfa3ad4726867324724b1c11892f30aa637bc41387bd1c59173e0458b1c88d30f2403483d300ca0ba40fc8ecf1da638142438cdd1912022ca2540f381e2023c8e58e8107a60f24a54846901e6025c034806505d21a042e78e628d0301946fe45cf80d2524c72f82cd01162ba2047d1cb03f607f423f8361096612e4078808f1dae3c6479585cf0d023ae411c80232956384408d809d12691a062e788eb295638422e7c06900ca3ae44758e1081e3001c01d8096811f03c474082b3011d03c6047847f013a03c40fb81fd01ce133c2e7865900f21c0c82245cf8e063bf203cc03900f103c674b8ecb007203c22decc8d063e4d82047c08f012d12ee34980630dd6495c1324469825e52d21b0c0011b9107ae01c937a81e7043ca5a82668003472c00040f19d0207dc0fe80e7099e0acc74b866700f311448db922a804b00945568159158100960b0815b154d000603d8e810002009423f92c703d601e424584911ba23be40788007008a1c42078c4431d02206ca5a8ead02560acc3438e071d3a22bc03fc02b0dda228203cc02500023a0423f92c703d601ec78084851e32110c03c881b01e501e62478f2b090a3c64016847f07a60f24003804300f2373c7188f3f1be63844177805101e201fc92f87d71d721fe435288e12382477c2ad8343259e393a078c1cd039e52ec7274079821e045c8d78e10804b39f40008e81004a12ec078802d005601e434087e681e312ec01280011d020d8423485bd01e211a4221846b1036011c7858efc8b7b00040128361088616f440d80471d063b2a2dec001004a12ec1b084691d0216f43408f310df23b4a2dececb1d5a16f402a8ecb1c0e045c2e780828d0319cc9bf45cf9d9638042e744699d021a04003804f00ee01c4932886f0566043c6f289151d390d8625d802500023a041e983c906c211a4003804f00e20ba44378e27296a043c15980830c623a5c6ff85ce90df3b4c4588eb488d30d8425d802500023a0423480f181e23ad402a886e81e30f4c1e48e2701e20ba2437c68710dd22c67068117293622c2437ce8107a60f24713949d05d111a61b084bb004a110c000807b08d23a9c769805510de0114148486f9d0207ec0fe94b50046043c11b86311d2d11a62de8e0108d201442e787cb822e020a2e7c7d70dd64b2474a45bd81d211a637c85bc86c312ec012800106c2398c2348077022e1f2a234c0771d3252c476981171c190d8600080250886206c022804300ee0d847118e1d0df238cc74c8df700a218c21b0c0250886206c00080450cb201dc25d886f0fb21f5c43391e50dd61fe4229836129622284822436180ee110c40d80450cb211a4021807b07a607dc1e48dcd05de470414b838f06c2173c74b8ed3048a12840b08b408b9f1a942e780770df23cc472984a10ab623826e6c0e90b7a1be40788ed290df1a9403b808300a2173c74c87cb9d4216f22e7c0511e4e38322dec5cf0b8a16f42e591eb01e23cc225dc7031cc511a671d815b048903ce159829080f30acc74e402580023a04079807909760094016802b005211a427c8e6c88d30acc74e8e1d0ce6154c23444bb9d0207dc0fe84bb0e06373408780e7296a3764159886f0f9641126e6c7030976531c6e64dd9899e3afc3404dcd9d023c54a5a812b1c160acc0288e9f122b4e7404144bb808a010c00380d5097647944508e5c897712ec0fd81f90fb221cc0418085022e0734739868508e2156c8d781c51bee073c6fc44bb83fa07e402b805500a23ac470582e7020501e67408ecf00ae12ec03c80830fb2479474082b311423a5a25dc0571d0207dc0fe810f0976009401680e709f23b2a25dc10f1d0207dc0fe84bb01ce52d426784f91da60acc76592251d2e21bc3e5c7cb114103ce0008e8101e6043c48a8ecf00ae373401284ba9b9b3b74a5a86f71da512ee342804509763a5a48ac10f1d02173c2e285bd0b96045c09186f923d63cc4a5a8007235d12ee450922f08dd03ce00080f309764a6a3f3c2b320891a0627a84f91df912ee740802b0df20acc75140f380023a0403c868081e304ac8d7407980560acc74b4001812e01e4037800101e23a5475340f1812e01e403780011d0203c407984bb0fce009ca4847e78d0e025c027826701061f5c37592c90fce0b3c9218ece8fcf1a1c13392431e3d12ee04b804f04ce3b5c6f88eb91e7e009c97440f3812e001c92780f31c263c62079c48b1bb100060788097000e3a0400080f3249e24546ec8f1881e701e474086bb012e01b403780f1009e099c07984bb1bd63ac4724802701061f5c37592c9254a0b0ca4b8f248977099c04b804f01e201e4037806d1d021aec079935b1bbd03ce78c8df11d72393c0138693114a020c7a187d7292a525a000ce810d76025c03c806d00de03c43f38dcd00023c6475c8e4f114a525c7a1400181e201e43f38097009e001c13380f3105a)))) (q (q (ReplayFast.packedGroup 6 0x68462351afa42e45662fb924122b12a9631a92d28ec73704699927908b22a943b14db1a75a22f4039822c954b4dfc1f082fb24ca109c42c915b154a3be442d880107de162c2ca859f048e397c9b0833d060a05346d892e3057e1b1c8d74db187c236c479f8d592446065c0ed52e380864b8a552c7190e5e2a943c7537f86061dc472f47118d3e08e43888651054a0f6415f8043294d4cb614c83d8a4470f8479f837b1ab11d8e35983e108fe488c3b187830e9e1d442ca859f24ca0bec213885710b245548ad82471cbe3be419e904d060a4de403c9141249a42223b1d2230ec6162c2cf8e91216a41ec9968303082e4dfc34f836aa65b071c9969024a6ff0fbc3c28303082e0f6415286e8a447167c530875124454dee85790a70de242aa9bccc991b62376c79f5373879a0efc1e9928aa2b345646505361879a0efc19c535b81fe008a9abc16700454d2e2de8228a30708a48c181c8a65b0d2c6b3cb951ace065463c52cd860e1c5a22ccdc11a6649e422c51af8f222a962ef8db88f8f1f1c646445b84d20daa22cc45b154a46bc22c86d50da64b3222cc459235e0a8478892cd9c464b32995c5030956140297ac7190e5e1e3c8b485df18854b36542841b0f0a4b348ff876107de106c3c292c90e9a0f3c11b8338a59b171496651af87de106c3c294570f4e17148c98a85235e1b4c36a874ca35f515c54283ef08361e142e291930f4e0a8478892f50e992a9622d91af15494c362f185e7186946be8d793050d8e00043c2917d25060f8417d842710b2456c77c8da6a60b1d9c7a15301848e0cf2903c74f240d36c677c8db0a5eb0a841f792e984aa0ae2967cef919311abe182802288b7106c3c286e30dc2116c55286c70daa0004966445984aa1abc3968458a59b2a14964524785f641b222dc6e10dc60a841f7841b0f0a46bc3ce87a108b61b5c31c867104aa0ce419e858b0b2a167c1e783050a7a0adc9c68043259d116e29483ef150a116c3b786af2592172c1e78717248e0ce222dc2a107de4b348bd92c9060e0c1412a872d057e116c33e833d271a011c2c5859f0a7a4b3e9da8186a59b49f473b51af8a5246ba964c3ef22f6464c1838650a583178c95cc5df1b594ace38c833e9c7f17cc1f88e3f113e10ac1158e9f253705ac01147d38fa6217a945d19326960f62941c3fb07ee31e2932c3f924c949e61ce8d32a43b461c2144fb9a43a3ee483281151fad49961fb8ccca4bf047c7dc525b860e0f6292bc0eb04411cc60d0821a88b7116c398867c9dbb3b7419f524f87b2464c1528650a487042492151ab87de46aa921cfd7248333bc0758ca0a47324a4909522f8452457c0368106a44b455c21052238c1e1074530822922be1d3c0369300a3d700640e451df8a5242828e5c0650f7946de5309497242d46be93e90a0a3570ae4192c32507b13d0e307841d0f590cbe19782ba9e7f3be45da4f378dc61942798c2f523e138462f88e109e570a943624f2787ee4622792c861084921fe30082208e7f1cfc44e887e9e3f0fcc07282bc9e3303a48af4f1581d6064c10d4f118dc21b12785c3f11c7d3c060d08601043d3bf61f7818101ca085a77cc6cf28793ae61278296954b091c150914688b3116433e4aa187c22a94550872d0e523ae447d886123e2109c67e83f507f60fdc6568d6b03f20c0c771878922f93b8e328875504ea0daa76ec3cd057d3b5e19482be9da71c6c46e4eb98e321cbc75c878e8eab1d2c3aa86509d9f20dc42b4ecb86064d5a75cc5df1b893ad61f8842a9d63091c14b4ead80aa4a0a753c3e129193a8e03993a69d43120c93c4e9f80124a2a6eac72f1ba91996203941684ef17e48c0407780ee09da1b0c66506c13a7620b94449d330234a314e97805252ba74ac3f127f13a0e1f191aa9cbf0fbc9fb435d828e0d720fac05b257104fe0fa813e8feb08d43fa4301846a0c0214fc233053d1eee11987ba8f8708cc3e144c5887a1312412c1d11049381e3018e069bfb100c6fe481b87ce206a729c0632765393e03a94ba9c9b177ca0e4c8d806e32322bcc69d0af139261f993c89c7f17c49ee4e3b80964cb20e5c4430395228e03088a29c67103c8b7489f83ee227a115c1f90455084e1f682129c6312d499548e180ee2382716c40f035d388e20d86e304da469a70ec2170aae43d2709c5d70a1a1862708c42b042a02ac0bc4e0d82fe085a6eac30303023752705c60311de23ec8aa915110c20884a2182d123e1381e20487969c0b0f9c2f3880522b6081c9fa91689c03177c0ac83e7040d37fe13492849bfb17fc9e94df98c0e105c3d44df78c0645548a8821f06961e5a3f3c5e50fcd37d62fd86169be70c144584df181b251026f7c0db28bd37ae0c9861c9bcf105418181ad070a378e3a8836c9bbf17e44654ddd878e0eec15c4163814600bc0b14ddb8c02065410f4dd98bfa186447288a70db2455493980e90441374630b8dcfa4061e5a6e6c413277d2986307841d0f5124560d6841506d122de1e683bd048e0ae2458c2eb05de02ac9f8486f87de21ba457c3ef073a091c437d3df27ed206e2f382088ff317cc10a47e7817e08223a6c74d24b51ef620e93048e2319c4a6042778d4a4724306827704511a0602a92c88a0b219c8f285048b9f12d445b45bd80ce05040ef81c888d31aec34e86e486c30c7c122426789e2) (ReplayFast.packedGroup 6 0xdec77c8ccd2446199407285a322e123d617d90c48f1b1c441f787070622043c22c82471e2a0c0c1c18e5f066e05340c082fb07c2043c3c688f511f620044308f31084e2dd467e8cdf07ea01f43a894ab03b11e3638c878f0f1a174c2f185df0d8e36b40728e1c9e2b1c1c17d83e10e22499478a842710b2456c77c92d29e2b0bec78a54e99e7e03942f98efd1782177c8b8c7910f1e1b1c38c936122e1539e20c917aa5830adc15c80e50d8e4b043c854e581be0adaa71c75729bb06fc1b654d1831e08a29efc60324254bd62f184d70f211c4617d8710a5670c0c9e4917d0f0e53428fcc3370e3205349ef91789d470fdc1bd84249aa302dc3638d508e231c448fc83831d4547e6383871107fa1e4ca6f88590f6e1c1c1ce83e120f636c4a6e4f15873a417a1dbd17922d2053495942db908a20dc8af822901d2063c16d83b706a53a8e18183fd07c2109c42c915b25ea397a467d4e103911c46388877f20d91c466e08711119e1c443c2841b28961c1c751928329be216478a94dd20bd3c561f094949d47106c161860f045608a48af81c901fe156c903874f1d4641ac827905f069218bc34888e7105e098a388c39d0e212176307841d23f11c461f7870729c61e1442e82471e2a0c0c3a884172792397c19b836d06d61cbc394814100e6061c0e2800f0c161c443d64f15a2b21c1ca6f885710b245541f08db116962fc46088f1517b9538e6258cfd07c236c442c91f090bb091c0fc870707de1e14307841d0452464ca70885d06061d441ec93c91cbe0cdc7a1836b054a1cbc394869f0ca2003c0c3485d8e0e499442e94dea9c30c140a0833690bb183c20e8229031e2172a6fc429084e0f7ca6e485d8e0e216442e94dd07be36c2a6ecb4b06f6304242ec85b1002216438383e11b6221748bb8b4aa9b70f3419f516d8c1e485c530822922be1b6439a818f01d245b2a6cc3e10f1d535e3ae87aca9ab1b7ca69c10b215d5346181917d08261e24771417b8e5e05ec19e54cf8d361d7a8ffc6e323fd4b2637186e1259153369bf87e6a997093419b46a388361b8c17586a31e85531e05b82088db70a7436d82e0a97b0f1c15f54bb82ee0cda7ecc10f1fb152d61ef87e68e0f0e7c38341e783ce08a2a57cf25121137ce1e283cd1be552768a9821ea783381c9e0821ea92316dc2e38502a87b216421353fb847a1aba74ec3ef1d391c1e17d87070f264fc293ac3fd24e94776a2191dd1e0d233e73294908e0f0fbc3838311021e11644678da10f6e145c17d93fb02e64c1c29690d0a7f70bec3db83e118964ba46b583f7084e525442c52e99d223a4c8be4de7a2b64fea467c2fb021e0c4422c83ef119e05cc983852d07de05cc983927d20c9233e17d88ce9aa31e44647c8fd1035233e3c2810f06221164383949d07f6233c6f3917d191e145c2958e76919f0fdc20d878505420fbc1f092831472304451d8d5103f2179ca1e851722f61b6437186e1060e233c32886c725d152ae0c7836ca93b0f84213885922b6043c18884590e0e52546158ef90a2e30d44189064a92b456c40285e710361e4405b86c726cd503e2da940ea923398c8be4db1a2b620148bc9169029a36c2383c707282f0bec9f8c7b720d94f4e3c482a507b14f261f782550e5a0ce292bc60324ad1f4e3e98126a4eb23bc47d92459bee3c92920c1ab24893a76123949c8e0f043c38393f12482043c17d93f106063a748ac83ef07c2109c42b885922aa456c7028f1902e63a54a4893c89e3352545f847078e0e3c6493282fb07c2109ca55885c9e3305cc920926507de0bec1f0842710ae21648aa915b29221e3c6d8c71926011c1e307841d1e321c1a42ed26505f60f84a5784268e0f1074307810f05f649d46d886d924ca0c443c9845907c24f4c66f8517084e21743f787d1024e1c1c03d86a9282d4d2e9bf9178a4eb10743078f43242e49d43b287610e9e4d2a9e9c41d0c1e0bec08793d3296a47c4a55c14d07c2216440294aaa96b043c17d841d0c1e4f4c8f894af90b2456c1f092f526014d2e123829326960cf2a55d17918793b3e1fc82e31d9e47c2a53c2550e5a0cf29f8c3ef06064fc2a4ec337067a22dc38c86c70f19526e123828ea92b2f749fa8c46a923174c2d185e3042e08840728c98a91b179c3c85463880a0882a2bd15b0f21512e0fd830522f551162f383e727be081aa1ec1f9083a1e148bd8305242e3d0c3b0941d239e4d6e080935aa83b094c0bb833ca82f091c14953f9851e01a414b53f581d6101443f53f1882e1e140fc8915035a0f643de82a300de041a9efc8fd22d13f6608492411fb14f7607487bca7a74ed4a2053c98e321e3a9dfc2d510994ed68af80ab245d4ece3079166a74f0f648af80af245d4e360b5817d00454e268ab821aa6ff461c2135379a2ae109a99ac859085149e68ab8220a35f0074082515987f20fec62e4763a90208a222cc45924f234cc6e08763235e1d9c8ac52e38ba24ae6264922ea4eb49d445e806f0f7947e645e806f2669456617d83e123f24994213885922b63be48ac87ad078a0f84932842710b2456c95c8e5ea5a7450491152b98e321cbc97a878f22824ae28accf4322b147e67a183e1082e45643d651af85f60f8490b91f924ca109c42b885922aa456c8d787ab0f4a0f141dd8e051df2167c3a7929326f245048128c1117ba)) (q (ReplayFast.packedGroup 6 0x362cabf85ff269956be6008c1f06fa2d2aa9fc3912a7d242648089091e4b55fc79250c587c64314ad89422aa7f569419395af17e232f466c83e305f6508ca9f95b1aafe2162ad7c2f90dbe042c86e55ad8b2e33d2ad4d5a91b8156ae12480e3057556a636f8ceeab4f00ec073519b881e466aad2c40f24d30fac934526d832e49b2ad1c30906d956860ab9178ab3f20643758e52ab3b0fdc1fe8d6aab370e441b542059906345c6a48ba327be055c4088805040956663008dc6a9af105ca6b55978d2e1942acac3a720bd564e1de836caa371054a8d559182ae05845e05519aa3233342018cfca32f09a48cb558f8d660a52ac6c4170ea2562e3d887a8aa6b206c089953484371004422915506a6086cac4c25901d20ba274fce9f100d561e1bc837d1a9155fe1f3957eab0b0c246ff45338a6a14cc187526f87fe1b7c2ff926ea29b09a4207914c85bb096416e526d88061ce49368dfc8f9305440ae87c8ab0709cc174436386c60ba2393c72724c505a607180d1004605a418481a9280520568aa915127820f348ee43b385422344480881123b90b8e0ab81d685bf0b8c1d982de87730f9c2f381f1102220548ad879122d21b1c18b82bd05320ee2ac0c6f30f2155fe402915b22f20c748b4467d88ba19f23f2c7e5053d5226a448862aafb1cac3938f36a9135224210557b863e45a2abcc3e30bc20584103557790b255d61fb842491a30f9c2f3880522b623428eec40923b955cea7e88fd1df13c062008f0091a3206c4688790aae30c5c05b86c7109a0a6415e556f900a081aa02c1a10c020d5ca02821eaadb0c9c699556b80ca041aab4c327154234faab3c01b001a039aab2c1191ed5558e6418ba303263522a92d52510ad55860ac8f549e6f1b8479b555f83761ef2aaec007030d556e19d80490671556617482ef2a02492aaabc2ef05d601bc93054bb849a52eaaaac6030812087aaa9c4091bed3c1e2048f06aaa317bc28185c70ab1553e28b8d98aa9b35846c0837b1779552e0e39014aa9310948ab93deaa8f0fa492c40cf854e033c97d55458b2a14aaaa1c289067955060cb8193195154fe3db90c4a95f52bc3cc553d847608e417553e3a886102430193e2a90b0414a42479b8e721e6aa9dc3030e5a1ca477147418f121d02a9cc1bb036a008aa9bc07305d154d67838811102a456c48387910dea510a1a6c4030c06381c1a6821ea4b71e1c92d40458086011419e54cb8086532aa99c41d27694f760038106a537063c9ee51cba396028274fc80103b5227e78583f103ee17cc9ae889f1d3e4a6c75a55318e3205342a654e3882a538aa97c1f7125a17cc53b53c18c0610248aa91512781490e0879242a863105ca18552d882a0daaa95c58319e916c622585490b62136aa94c28f052e01a48e94855807a061a270c85509c1549e42e8292aa4b4544703542387fa109a12dc25d04b6508aa91c7b108b15486306822caa3f45d4213551da2ea45a2a6ec30329b9546e30681bf045954661ff84071ad5545e12c828caa2b103c8cc5513880a101c65653f9819a4fe401155118c1e24b2a87d1870849543615082b8aa0f1784a83550ba19a001c93355098bc20f7ca83c159040d5416032806905d1540e1f7825329c9540632186490dc945c61f7825322e153fe0078021030d53a6207842e8dcf1a7c37348e38b82033405a4327864e53a4471840d1b0153f61f387e6a9f71b64a214fd182123f42471c32729d2238c2088d8091c70c9c4718d809aa30f9c8bc48e3873253a4207840b078e0f141f788e3048e397c15c867108661dbc6a8829700d2474c31f86d72282312c5f894f995422f723a4c5370e921ca496648e3a9d20f141238e5f11c60a3a3b4d2170ed23d0aa4ec4090c065274a2154f7a0ba0d2483d4f9589063e523c6c4090f1952561f39494a9eb0c0c1b454e9873a53a28e5c06723950ede1f383b6a9e708a4036915ea9e30fbc0be80df041d53be47791511bf947e62df822885b3413c7eb82d920d1354612383ef07ce35448fc8e5e9aa3179c1f383cd116e35448c254ed80ce070aa75c3cd056d53a619383ef085a3602a55c03b01413bf62f88efca6b3002408152d38a7a1742967c601081237f40d0949c9543101455041d787ce075c8bc432986520f62964c84510054b06181875106d5489ea70922380ce07226d8c3e71b6145c601d82b6a2a71044217478d85420ba48d380e90db21e347834f3f84aa21ba78ad1530cc93a7603493589be700f419e4aa18dbe495c3c6d15328851c469e986510eaa09c41b54327883e0c9a383c41b259111663a88a60864f11641fe83e115420dd4212885922b6215c8aa87930f6e1e343888707070e3be46f98e9d1d260c9a74ed1411ab24f7c967432783ee0fbc20c83269be721648ad91411e7d2a8622c83fd0f1a0f843888aa111f621848bf4aa1848e0a841f78e9d03024b0222cc39d08b10c9e8bd8327260e369a22cc10f0e0e0c4422c878d05421c440fb83ef048e0ae48c280e501be489c33486d70f12192432586bb1be645ec72f841b05f62a823c6c39d0f193876224854a91eb17fc332478d87c21e3417d83fd084e21648ad885722a21c441f7824711ea0c0c72f83370e3206043c785a30bbe1e6436f8cf491eb1c1c38883e10f1a0bec1fe842710b2456c3c987b7048e53a442b915111ea) (q (ReplayFast.packedGroup 6 0x50c1ef926505ea109c42c880510ae0c9c087957f2b2a0ee20f0c1e1045114ce42c915b100a215c0f8881b22f245a4ab8948c877320dc42e81f12a3254ac82782ff277e14ca1aec24b0e5619f20b4c14312f60d744f995b319ea0ee43a8838f035a07e43c2841d23263d0c1b7836d04de0f341858169057a1b54a6043b996ea0df41c882fb20bd0d7608782f507be0fe42138857106e21641ae81ad071e1d441dc435d8c1e10740fc87852afe53cc114947b20be0d749d353f1856e1aec33a86d6a7530c9c68b95b31b0e200c8aa93f50b06362a971d27d0a523f7a081c01b002a040a1dcc7bd01d20ee2621c0190026041a1dccf4307720dba52ace4d0b06310a528c7510f5925ee99a8d808a6717bc307841d03f21e1499b80e905c20a641ec853325c51cfe26385d08db7165c6c3425d87c6200c4038805101a20dc421885911f61b6c39f948d22d2561c0ab913b05fe1c8438e81d7064233645288a5500560b7c364922b04ba52ca39fcccd23e2352236dcb7523e22e8a348c5e707c641e49d48e8316ea2e8c4bd897d07f23cc4767885710b21a4441b915b0db652348b486cd0e3a1cfa9d4c3e310062014406883710b223ec214948d22d233645288a550d9a1b2438e82df0d221cfa22bc4570a554e2e1f5934c86af0de41ab534d8f624f9299ac14323930fac9f44df78d8e0aea1dcc2590db20b7a171c3e72ae5081607182b682873704a9f814305c60dd41c883a727e2081417d8c1e840b0c9c8e482fb04090b8e1dc953f028637da102c3e3064e081408e82e2a5bb0ddc6b0527f88125522171cba32ac60b8a90cd58724fd4036185836a9bef0c9c3db93f120f6472490c8409252e40341bb8df7183e200c1f385e72a694a5e13484130f19486617d8c82a3930bec68b50c584d2104c8d34fe987fa52ba29dc53b0e2d28ee3b38a3a855b0bfc1564a3b8ee21c5a388c9090f310ad629590a082870ee4a9f81430f6e0ef420c82a1056a1c4412582491476486480684031fd2473c17486d904da09f48d190c49fd30ee4a9f81430f6e0ef4388824914760ad490c8fe9239148661429218a3930ee489882490832469ca8091a31ac203fc3db905d20f653dc1a390b5204a1a6ca40875e9fd30ac43db82e704fa4dea51dd13108320a8413483911b9a37fc8d39501036a4d6a388c3b92a7e050c15a841905420aec51d83b92a7e050c1de82b505763fa43db841905861c448d386bb08d21b94356905d1f8e413485390952b3e4e42388c2e70e22472413f9219a0da3f1c08e8f7ca39348648e44711821e1acc141852b2a9e1c4290cc10f052e027c295954f21a244bc37c9128a393553483d4fe9a2621064134839106d6469ca8091a10d761d5215ac2b51fd144c620c86450c961b94a9e50c58f6e0c9c86292190ebe1e0c2cb8732a18b0c9c836907b22be56bc30682fb269942f617d93eca01b0c9c6858c111a920bec8624fe98f6e043c85e86b30a56553c8504fc98dfe429a79dc5e72b61229696e828c8e2343447e4811d1f4d0ab61bb948a82870ee4a9f83270e22229415683b90542463c20c81431477473c17486bb04da1b920a1c7b707720a8415b824b231e1064193810f028614a493e86d71f92434435d811d1e76469a0a1c2a103f2106411b824926b6568408087b70496570436991a72b8619440a381432b8d0ab61dc953f0e220ab2452c9af1432295c51d83e307fa23441bb938a855b0ee420c81f9064e1edc45282ad135e286452b8a3b11a20ddc17d9334914b464c52982fb1dd10ab63db83b908320a84193810f114a0ab48e782e90a5249f48d191a11fd24344a6081172a1a3cee13d8fa6855b10640fc810f24ce14a493e800b04923cec156950c914b0ee420c81f90542469407180d1114a473c17491a304d655640118741028e0892452c3b90542038c8d287b7083207e49ad95a12b82469cae181470286403435d846909f21b94356869b214e42d482e9025212a422424188a4a01b0ee420c91a702021edc193810f2a1a571c8068287217b429c83686ff215540363db93a9021e47243af95c50d660a24295954f1f4e403485e913122264a5c81c55c78d5a1a6c34e95c5050a417484a90b51efa402494b9024ab8b0a543c187330b2e165405055c3883207e474983d8ab830a8413682e70ca21b4c36255a18f0e0c341ec471188320a841348dcd234e03fc5428711231e0adc35d8237049609241c895a08e230a846e6810101fe106413491a7072207e408795c124ce4694a8091a32b7e1c42ae0c24900760a32adfc6450c961b92388c39100460c2438855bd8032002c07355bb8032039aadac2b72b4e0a32ad0c7552a725172ac8d15522a24772ab4c7230bbe056c191553fa9f20ee2a95c3e32b2245e2a8cc3e32b422e52a89c379064153e620692688f3717fc3cd43b999de0ee417a841f27e10ee66e09519064e0ee4635956919790ee6a8c8cef2a5653e41f583e32a2656d440d9179016e0ee4a9f55b590064554a9fd257194154ae5508c82a87f0e441f5943ea99b0f7ca665519ab4a0c9ca9f95192b6a2fc465e8cfd199a33641ef8377084a215c42c9151100a37f4abc952b19f156e60ad8c42ab6b56d4ad282f527e156de1f28ef8ab6b56946c055b3aaf223f4726553f9b8256943db953e92130f9c48455b186fa543c741534d9a2e) (ReplayFast.packedGroup 6 0x155c19b55c998de37f4642545787c2515aae3c59f0b1a11ea0bdc39f02f55716a878208ab8717ec2fe85f9195552260759488ab8317ec2fe8ae0ab730fec6ed55b5900a206c05b83ef057a0f34702514f9c0a206c1e6914ea4670fec919546381d6518aad7c07508f5203e4078618a9eb1a943284fd78bfa200c40291551152088408d86189ea73f5ca7a8f5302463f7aa72d4e508c5567e2fd920cab2b18d423d53eba7d6241a6e7cdcf0c31561e1e283bb0671561630d84e308513efe26c8fbeaaf71cbc2ac5573828a061aab1c2372ac514d61fe88e4808b0114933416f8a6a05baab8c07d03b955b63ea8f06aacb0f7c104556384760ae2a11c3e12845556602b8ea0aa9f1b1c0005545aa8a118a935c66d08cd0d66201926b06b155361fe94aeaa93176c2eb85d51861539602694e49ba317ec6e8554587e205f4023820e9ed7497c7b55541860a0f4418392d2aa7f0fc49fd833b067208dc9c6553587c25262a95c40506594bf611b92fc9f6f08dc7db551f81ae008a0b7c30502dd54661fd8426a9eb3f5c08b811b1ee5493e1f7924ea6af010c9ab4fb784720a327a8c67308c11d6620b87592019047e08f8f511f6e3efaa36c1a106593ede0888f729ea3045408c8f50901f203c10f411f9fbe3edc08f8f529faf3f5cab29064865b17f4a36821e864b0cb419253418f0a0c0c9a054e587de011c0258edca4bf497c7df811d1ee5497e09081231ea13dae832925f1ed5537e320853ca32701b403794f48d5f464c35783d8a9a301ac09b54b385a20b3482c54af87c2547ca6c47f981b61fe2a46c5fd07f6522e30c880f0441522620294a4a8df17f41fd946ea90b01f428a84948fa71f4c21454378bf215828f5c01123d547768a891550542104c8ee54178be23922a02c099026d4fce1fe83fb19594f762028ddaa5c707e4971822ca77f0f9c402915b1036523405b8df6a75319948cf8ef8a74f467c3c84d67836209cc1b7425da0da097417d8d808ed31da46b353598be208528a9c3ed22a50e561c48395061d4cd6032935901414c1e1c8826926223732971c36507b110be8a092e284bb02f421783ed0822097296ec39d294d4ae612494e4a4c7037c0b8820ea43b107422c82f103910d961b2921ca4af00249ee52478012001c0825243847a007c00a81c506e548760a387158e2a0c3a90cc2ff080250128d7c1f103e62f72070c5f302e203828bcc1a92b0924164828dfca2eb0f841bb8e4d22ea23c282fc72f27e540fe1ca94368ec718343b14fd987e64c1a10dc19304350ece1f5840d07653c667268db89c1b17c41f980df1c191e6e201879a9d9f101c92b4dff82ae56e252bc413102910be217841f282d084611f832081c303841084a55861220e2529c597194927ce65e8377199926be1f0879092fb170495c497b880210246b548b987da4d1a41cc3911bfd1a4608586a68cfb162c296442fa4e2360212ec3a3085d050e1be921d1d0502f60878143266a02f433e86911b020bec6b0956d06ee417c3bf825c8ed355045de467d864e34cc0a180bd266a0974982933705ce19f4193810f0ed230f41f0810f05f620e41ba83a70efa10a48338859100a456ca95948d0dfa22e241cc2fb25ba417a3b4d33701fe106c3078229072206b43b4800f135e25fc946815706fa3fda3b4c41b03f21e141c8942b23260a84a9c8839049256d233ec3271a2e307c17195b31af2361c5298a57183e388c15093370ed21b843ce957d0cfa194493183bd061a4d6c102c249040919f612586b10daa19f245cd54520c91da620d860f0452295c52988391a92345c7a18769240e469c2cb8ba3117248640ab8ff69073106c13490c50ea20e44acd942b0616469479b472b80360054a42469188360a841348dcd218a1d441c8959b06de08f403691af0d211b6e36c90c48d23106c15082691b9a0e44acd836f077a0c2c0368f3724c214ce12582b684bb491c4bd4169871e245205ed335064e02f46008bf1183e05a4798885710b245548ad8a551e3105a605e8143266a05a412e832718022fc460f860f05ea14cc60883770efe417a299d167072256bc82f445781620ee212eca610e6a183c60f8bf107f20bd41938c0107b60eec22c8c1129a2115a05ec3271a664cd405e816904ba25ec8ac83db05f60e9c299425d87b60974348915905f6537c42b885922aa2014a9595190bce56c42c18b611e022f12348c25d22b20bec1c8842710b255fc7ec425d99b22e8c64185e727523a0a05ec3271a66050c30780bd22ce05a41ed9335074e097417d92650a67109c42c957f20bd0b6e81f82d5aaf645e212ed5b30db502f60b483bb077a4cd40a18533266a02f417d82f919b102f61dd81430c1e08a40c7933701d20f6c99a825d24ca537c42c880522b6546440d82ad017202f411885e722f252348b495b102a21b34364871d16ea25f412d425d8452063c0f88cd91a922e8c2f382ff07fe4864741880304ba213416a82da8a670d0c99b80e90f261d441c88f4306d61b6412c853305f61a42299ccd905f214ca348c5330d223b3c1be8b748a67336416f86912afe20e222bc37729110ee62f7850308ae14020b4cc3d12f605a467782f5248505a64bd832702d234cc1dc82e319cd0ee617a83f907be14cc2134169aada25ec1ef816924ca0ee466683770a6655d21dcc97b02d2))))) (q (q (q (ReplayFast.packedGroup 6 0x1e14a80426389221aaa130c4d908a1021e955960c807f09ec142808704c20d1c01f837108e23af41e883cb06d21d9c3a982631dd111c6239848308e1098e3c387850ebe1d9c34d8262807f0d1c130808708fe0a1413d83c307961e14259803f0af61954794867f8c5610b43db4655890639ba01fc5c30b9215f401f867b270611942a8853f0aa63f6432a8ef71d8a396471b88251e9d19561e183d1067658741e583690caa3aac7218eeb1c4a3bd41a8855f027a1ff46848157181d1956b0e86551c7a3acc7108ec30696157c18e8d088cab0d2432a8e571c2e392c32b831d0e16236c95d4655a5a220ac44e86550abe3c8c4128e2a8cab0d2494c8d090e861c7471a44b384c212cc73c87031cc912ce03582612962399437c8e84868f021c23f8e03068d11be37c8f32868f09ec142808704c211fc01f846f09664e0c91485750aa60d1a259ce6f090639d2237c47f007e0f2c1e8846f06d616f40f29229038e0d1c259857b8af6121c2468efa8af73c5c2418efe8967170c1e5812d22bd0d1eb0e847f007e0f541e1867b270611942a8853f01ba0af436394a90966121c79c83471dda330c75b8e2f1e6a0d2438592f9063a236a259ced10e063c5a239c7671e5111c63b38f1288df1d9c74943478caa195cb0d8f3529523d1a131c6f91e9909861448e7e810f0a24131808704c23c6a043c26305125884375827b1d763b64916878500c6394c95d92530d1a0b0c1a180870ab64ab47a04261851209ec14282631db258843758eef1d7609849b58e5084c31e243c2805f26da0d1c346867f04c237947a04263ac4248b4375828504f60f2c1e88e4108de0da423892f30d0e11cc7218dfb096639641a492bb04c6392c16784a727463952259c78506e2392c0318e5324a61a34161855b255a3952239c6870f121e1402f936d254a09943468ef31dee0b0c999447184f63982237c27b050a588472084b31186219c237867f0d0e3234b0e446f84f60a14b108e410dd61e1c3c2847308de4be41a1808708e21a842bd875e88e348b4375868d25f20d0c13282c30f0e1e14238875f0d36495479044718f121e142ad84711c29021e1428e692c421bac0438e8e88df11cc13d9621245a4dac2378eb29c0715cc9dd4c8d87a20f2c13d828506e20dac22187890f0e08dc75e86511d5e19e47618c8d1c4215cc2de447388e611f47014e15a6663c82701c27b1c0511ce13d84731c0739d40318e6099873adc0318f1688e709ec14284731cc239a41a48e8e88e70f441e5827b050a0dacb108e410dd61e241ea878508e60ba46618e0325e60b3c7548e149c071e243c28e0305a23aa47604cc384c6330c70184a5013a3adc08d8ae488e709ecb1086eb08e6098c730447384f60a14b108e410f121e1416184731d8a0b3c7a58ea98d3a1bba239c27b1cc209ec14296211c820b3c16183d107960dac03380891d52027c04e84430f121e1c3c28237020e47ac2ad84730e861944377870b0cf23d22754c27b050a0f441e5836b1a9939063758ea91d924b4472096251dca0d2495d8ed126d7129c9b55625a45a0dc492a8ed0ac4309ec14488c12c423b6475486871a9e3b8435586590aa23b32b11c6f71da21a7476f5621851209ec46084b31cfd4cce34d86ee9d7b1e243c38237088219ec3284de585861bba259c03f0f121e1c11b84b308863af433d86510d3a1bfc37c87031e8a37947994ebd88861e243c382371d7a194433f869d2666587e37c8f089d7b19d433c961f0d0e1bfc75e561f8dfe353c7a344b3896658746a7961f1e461dc4794561f9a9e583478687711e25587634286871d6512ce01f87890f0e08dc220867b0ca219fc37f8d4f096615442328f4709e21c0c79a4ef18e063cca776cef129523bb2b0dc6590cae3c32b0cc69303ea1bb40f55617a452585601f828eac27017497b5611a4161742b07c50d0d9e573ab06c65909064a22b05c3ed041d1f1e18e87c686c70f341b1560989c655d2170c3f905ee109c1d682e0ac0f1b7c47256038a3203acb01560587f617f490647078f0a1c1ab01c5fd0bb2522ab00c5fd2b9d57fe44488caabfb05646a895fba376377aac5c4112b1557e6304840f045157de1f7917b27a61ba2afac2fb15c920a60fa94ad0fc620a2af9c0db09fd57c603280a0a5df009c97755ef8056020a929c69324a557b601c8244abd71074114537fa6fe44f2af4d3eb2841480e2fe86192406381a6e7c5fb1b9d579e289851916355576009955c8ec7103c3b155e5832610041964edd87de091c76e48998bce184c44c91688e8b35443a2821eabc73a0c3a28ddaa4db0bfc93655e187d64d52aefc4190c1e4cdc11481a726b55776271861aabb70ddc21155d98d2e11d2aebc5db159150967268723284957561f18206a907237c3a1534790c210a28a6c38922994b061c392c08e6310043985179871e45e2788c2a91e214c362ec930c9bab0fc46ea4361806a0d822bcc3eb268d14ee1f19482861b0c3429d407580ea15e2ae9c3d300021b1c1e082bcaba300ac82247dd80c61f726ecc4091bb122c6a9e88b0a8170f84a0542c180da0b02950c6ad25411ff603187fcab9f1764a64433f87e24e349fd833eab8b0f7cae255a183f65682335c66b1e7d26de20389b69c170fe470552058bf6481430b55af8ae656baae6c3fd07f20fdc66755cb8672) (ReplayFast.packedGroup 6 0x4b7c9148ffb104a406240fc443025e04b47de88ed1fb91c962218021001e00e418d9377103e235c973872526863fea376c4430dda1dec84a46ed93ce12143bd8f7d0ed61dd43c090b5216641ec1448283209a4174a7b803925761bb49bb49e788821dec844497589a223f43bd8955888611044aa907d090e42024aac481091a423247ec44308824224240909491b712447ca40bd83fe02f244cc89911f2202c6a8814d07de091ca6d9184913324ac438c6c70c451a9e3538d508ea70c0c1f794188d730bec2144691846608d44194679880a580a314c9411e62296a27dc2f723e113462688a8509f6189e3488e771cf218848504623848e0aea268c4fb14ca179c31186290c4e134422088a9100a456c3508d51103645a4495814d016e1c64363955114f918a62688629115220148ad881b09b224aa314c4fb14ca179c311462789f6186c2688a6511521a8447e46238c521862268ca6509a213ec1f385e703fe0084007859f0b2a189c30d818712ea18a445495cf11322014363871910363a0c05b8edd141d134643884fb0c4629942f395b309a214743b986290c3222a4402915b1aa2206c70091691256053405b87190d8e167c2a1cedd12a9134627d8a650bce07c433c86290c32229c454880522b6354440d91691256150c41f84d10d7119e627d8623150918a62fc858b1501188e3a986790882188c3148e6f1cda24b2438c4fb0ea7110483f44fb94ca0f9c2f384fb0ea6189e2c585990b3e165454d897f152614bc43846218c4e18844964871aa0e05643bcc807111e152a3a9c5e70ef21d4c43847798bce1de4438c8a90b161d7a3bcc5070882201440d80b722b624ac36384ff11fa1ae6700859f12d913ee53286b90a0e21c43bc84fb0bce236c454915b12561104402881b016e1b1c27f88fd8b2a29c246dc75f0b0229f23bcc5070b1e1de453844fb952629dc2f784fa90e31ae4532850707ce179c22095b30d4222a42cc858b0b3e1d7c53b877312fe541c40688fb12561ff636393648ebf1d7c30b47c787fa10923bcc5eb09f51dce49e83271431135e26b90828ebf17e4540475387ce20148ad92f510351bbe2868a6c8d731354269868a8d4f23f449546a1900a456c6a8854722d11a6e38c814d28891a463158e910c56187c3128e93125913ee222844109f613f436380b70d17323c49546798882422232fc54708a90d7e34d92c286b70d7c1ad408380a2046424980828cab1bac916932f25f115161f68e1084c3197c13044e18a1a3642259c661245511ce1f39189125511be167868088d3047402a868a88a71e2434a87850dc90986019826088a30d0c2ad85bc868f1b3c49843318dbe366a131cf1b1e061204796403f807e08dc13183310cea1a9413e83471db23b6c3c487850de21b9476f4347846e098c19886750d4a1e243c283470dfe1be43728f4486e31c2c3e3403f807e39d2198c7890f0e110ca7a403f807e372c198834784c609f473f433184c61e243c3868509160cc4220867b24960d1c3c492af06e2114437c8f3304ce3d12228c7891db6099c76a43718e061bdc76f434789161a1402b88708663015c75083311e1a19e41318ecd0f0e1e1437f8f050df23c24a8094c08663122c342805706e1098e7308263007e372a131c451068e114c413886708d20cc422884692c36114422986eb11824e14131446988a2098c24584530dd623041a3877908d24bb47704469868e114422986eb1182098c245877908a24a2432b870308e63cd2198c787066219e4399853f0ee63c4c32c84912589098e22882631d7a11cc23487032c4511a676a8f170d3a11ba131c453105a1f6c413886708a2098c234849309223bfa234c4691d9a1c0c77f446980aa1e140168ebf0106144476a8f170df21bfc79984691e5d098e1a3877908a61bac460882d0fb60154228868704c611fc2508ed125de1bfc6f682b31e39098eb0d82631d9a3bec259961e88a70154228845308fe124c248848b09c23b342398ed489c34bcc34684e108e63bec2598f0889c33ccc78b93a31c1d11ce02683d5078611ca229c451068e195427087731e2600b422944e188a21954348854509c23a222a2c055068e114432a8e65118e1f6c97788c1245a1a34979868725f20d0c34082c31e1238246f480ab0a8a4a94723806d0d423bec92992cb0ab6043c8f68083005238a2350c7890f0a3aa22a2cf090f121e149998f0e89c3114432a86911186219cb0d8687046210e49628ed308a219547328691118e1f6c01681990246230c43380552c364b142a28ebf25de1a04162868d0d96130427086b88d23586c9cf44538cb21e1c19886790e6614fc22991b1273d1956732805508a21a3432a8ef108a21a04161927a8cab01543468ebd009a11441a382870dfe195434d94b71e89195637f80550d1a3af4348869d0ca91a4675e86a71c8a3d1232acebd0d020b0c3c2869089671e241ea83cb0f0a1a749d182e90ddd11ce9d094b7057911461a382871cfd0d1e1a384511cfd0d1e35682370cde11c42398e690f121e1c75e8651068e1dec794434787960f4425984850ed60dac1a386b314520d243bd8ec6868f3b1477283d507961acc1a382eb1e960b3c4f344b38ef63c4a239c451007e374c3bd8dd688e31e243c384432b2d114601f86a90529078e0a081e303910dc64388d4e868f)) (q (ReplayFast.packedGroup 6 0x8400b81c512c2252c4bc895d129e068417b902688ab115451b8195138127162e28021002e0bc40e28a0f12e3472448ecded13a225c44e2915712392716524890f14612476909891d07f6289248ed2131bb628da1a3c919068e18444e28529123a1ec48a0899a923b24641a3891d0b8a008400b8a4908220bc40e28a811bd228c47809155114e186a6f4c4110ea20e341b683bd2699271648c8347138a1ec452449c5923a24641a380170b8a0084524841105e2071470b90389233146449a4347923a27141f080332c0224648a083469483176c1ef9604938b247417d85d907c2581248ec91d138a27641f08ded2c1e45044e549d98066263248ec91d0a3217144a584110f620bc44ec85f9148226342ed8de9207e26f2520c3a30f62454a35bc6b7242d27aea3895788ddb110437690888b8b38f42c685c51c8200cc4cd89ad13421c961f08a4e8b8b38f4324863b0dae1714392859f0b2e16344d38a4107c227ac4ec89cb149f17e4b0749eb8bb217f43e689ea948311045208a4f1486112c367908293d7192431d86d70bb20f849478ef905ee27ac6a7c3f31a9d269e20889a69c831ec49e74e3d8b8a303c11747258c92190c99b87251c6938de01989909c6b4c1490b4e2f8a1a579a2e2c5c514161074307859f0c2214ac22184410452079449a8a650a3238bc7cf848314fb122c7c44a0b8ef61dac53049a78f6251322e2c58d150238d46f685970f0a2744524893514fa146420887b1289a17544d38615114e22a48aa88051e024fd4abc8a3113de282cac685c522f938d62c68a8113a2165c1fd893514fa0bec2ea832d251e063c0d083dd1462282c1c98a0e9c5f110c22090e911b6442a715d21d045138a644388ac94e74874af5496d87f61764539896d1c4306541964e17950206544b84e1589c61092684c1f91a11383e2da855894e306045384e09883a0bc26fdc4bd0b41266e019899a9bdb17f44e84de98c2a37968dd853a9bc707dc2f9892c9baf17bc2ac4dd3880a578a6e5c415035a4dd26a7c0d9231d34263c2951099871c8c8024c8d8042003c1f98c8c991f036c27e4c8d81b2505c0c5820e981f17cc7244a9b8a524262549c529213529de0c98ff094e3110422385f12af529b62f980db042d24f61f4893c94b710740d74a198be65142507c303082e378a4f3c4851ee9267620e922e8fe30f943f88e4c92ff22dc72f4975a30e081a49ec30307020cea487c3e11d452436181838108160da2485c40f28651bb622190950dda120c85348fd873a4c02476d1bb0c352266010800f030e269c44c900891af1464498489992e2056453e421d81d20872435c407240921a628c861890cb22a4410d15b1c99207e20b92c0901f143c30c47738bf65082392c0fd0dd11ade3b28f428d430414939466380662672313c40f273118861cb95468aab103491f4547abc2474a2a1c2e7020d15063b0921689b310640d744d18b6a10aa22ac193032e276221bc5fd0802203a130c2f10f62162c4cd899d0a260dec1f096090c35083638d871f0b3e162c23f853f0ef61d9c05e85d30b7616d4221843708821154840908d1cf642942a385410d1e3ffca7f820d0be654bc7e0890d14e609842fc88650c2e22d445386b7107d11562cf847f0ece115438d871f0a7e110c21b844120fa424c2a386831ff653fc10685f31f7a243413088650d9222d222ac6850e361c7c23f8033086e1b2426885f312161152268c68508fe10dc4868455916a2304957422f8066269a0f6c41922bd02f62cc8a65088602f2019c44309a200cc05ec0bd045e07b473984810c4d08be2218e7509061bb473f41ed8c4223f431340bd888239bc8448e6d0c4100ce2208033088641f426889750dda420422a861b115220146a8848b1ede11fc83f80bd22b624ac8b48719045e07b483781e5202e2094828827b277d08be363802f029a02dc220844320fa10dc00b800f014204b48308fdb00ba028c331822f0f8a05440a78542845f08c411784d888ab02f40198441088641f426889750dda42042458f6f20fe10dc48784550ee604b48308fdb00ba028c04c897f0cc615547fc802f293d155626884410066110c83e86ed2102122c7b784550ee6026450c80bd016e07fca7f85551131198e416882125e64e4426cd05104f6410222ac0330882110c83e84d10dda42042458f6f03fe0c44ad98a9309b211547fc44d98042003c0f4818488ab055c2cb897e817b00cc220844320fa13444ba86ed2102122c7b7907f08fe005c007881b1f762014406812f115223ec96f80a10c3645a47fc81ed0ee60c74837403389a225d4376847f002e1c942428483212e3dd440f9075006602dc097881b25be20144068fff115223ec30d9169063a1dca019c4d10e4a120c4ba86ed08fe425c2428f75103e41d400b800f1f8200cc26c866325be48a40508fff203a073409e84551152186c05e893c88ab1a84abf886b08a9198e2688725090625d437684851eea425c0968fe120ce3f0426c8033295a1f8c43484551152186c5424455a2b61a848b4866308a91366324863b099e136436b90a2903f005c00781ed014204b4142827f20ce3f84823961920ad1c96268847f088625d484586ed211a42542488f7108861d9c3bf8771212641c4848870b0d0619640ff84430e4a410c13d906320a6207c2218017001e) (q (ReplayFast.packedGroup 6 0x3f5ca1e494186fa13f249acf3122ae3b3a498c2fb0a32483240bc00f057a0ae405588169073003c20982a1060645f4a2581fd2ba6532c01191932b0519d61e683bf066d18a600780cb2a3d171600780d323ad151e80a8f6d039e3fda270c00f0cea53021cac00b253902f628984e0802f003c3ac8f36801f02f4542800f0b8a005a019c38526d1005e007859f14ca02f400b8546801f003c1ca40218a320becac2400f804224c40198017001e25044c389470bb20f8417d928f13be28dc45388b311262184314890f0852109c4fa8a3f06ea0df41fa8a1f14e20c0c1348a991072538c8fa818f153e1cd413b493187fa24762ec83e10f8e24666fa92051152456c37a879091af0bec3e3c5d907fa17ec4ae44e38bb637d427181e08ddf146430d46eda67a22a2350c0fd0832473a331c3dd06fa1092324c75708a918ee1f0928e8067005c01980bd150a003c2a3c7b70dd9110628993eb0cc90d1e30681ec806700cc1ca422f8c0e1e92019c021045e29942c58547114e455401986630b16003c00b89310c9218ec22086d7068e03649b34033923a2764adc8033135908be35085b51c9208ba350ca6503da198e0078a310a8e229c8a88a890cca27ba2a3c00f1462151c220822e8a8f176437786188883147422041e187be1f1a010c017149100767b9907303aa3ff200bc0bd150a235c00e8663126200842a38e43002e0782197c0e91c2d078671581e0802f008400b86490c7603648dc86d7074a4d7a010c01707d6192431d802101b246e436b88d9065d008648c801d13a2008435080bd150a007433189310c32229c8a8898d126a1994544498d80421a8405e8a85003a198c49886191152201445391551bb2261c909853b147e452450f4935a2a227d44e289b69233008435080bd150a007433189310c32229c8a889b5131a19946ec89908d4302f42ec8a84865f005c324863b01b246e43af8c8d2c161b5c19741e193b2251c71b8f151e0d008600b80bd150a290c377401d845e103c00b83eb085a192431d91b903c21b5c00b80d90c46323200bc935017a2a14007802111ae005c00e86a11c8e2704010c0bd150a003c01080bd12322a12010c0bd0c9218ec0108a930dae29e454d4a93a282251a010c021228253e472340218042271405e88d71525008620783eb0c9218ec36b822f00421d7a466c2f9080e2332723c0bd150a14642ec89470c8638da53cc6cf14f1270646b801d002e041493980bd150a24648a0852913823f7a6f1c40b1bc539162fd86648c87101cb03454787d6513c32180170a8d390e20691a69c7b0faca2741e1881e0364724960b0b6a0782715c0e911ae38dc70bd4b305b137b606c82b69bd3064c21b480f8bf6203a6f1c38126e934262048dda991f56448ed4a818ef60a5a521d1b9045d28de30b8a318bf62a22514c3ed26a928963e6879093ff121c2498f869397450436b49c58dbe27ba4e0c9d113de03ac49a464d8bbe14bc0ad9424872b02f45424021881e07e4010864d125a0a841ca83d8937b03f4a8d49b7a88626dc3cc49ab87164c524d0d2252b71266e87290df0906438a4cbc40311c925e6476853a92cf3e4c4b38f9c83db03f40f6497187d6466a44cd3a72885134e05b8134888b13542698fc288831114220889892db1ebc316496789063eba4b0c3f9084d255683f8fbf2131252e2049204928f00cc4da49318bf617f44ef492d807e0f541e182b891af192432186630dc922662f98c8e8ebf0fb42164663817a003c54244438136148a106c3fb07be45fa007c021002e1714007860f083a08343d88e2a841b292400786490c8638d410686e904c303f499b420d801e17145058d090ba609843af88a922b622b43f7820d0c2217c42d087850c1e378c3318899266e110c22080e90f5a01ec29484bc9133111c49847ad85f6049a331c50d11ad083600782611a12198c0078d090ba61d7c45485c5041a2262331c5d30ebe22a48ad8662841b456c10686638bde00cc4d0844787c23be2106d15b0ba618442d085f50066133c4d583e10f1e08343c84261801e107430785c50886111c3a7857d037e198c48e803304c2265a331c00f0b161e143078de30dde111c221874f0afa06fc50585c50c22186c45988610a46251c514890f12cd003e00b85c50042003c0e1896112e1003e2e286490c86008400b84170ea2003c17887a7038a115437444fdab72455ca4c4455872251721a3c663137a00cc1f2898d2c1e13f44e5400f88aa47241a385c5001e2744331c22f0cc60f841f289fe8cc737b427e960f12da290a27ec4450882036c2f9850309fa1b1c28395ce801f111c22187510c1615f40c7800f08aa00842e2858303161dc43bd877f0b161e1430884410f5a198c2e98ded0c2e229c8aa892d1bc61bbc2918ffd213e41cc83f909d128e0dc2496d1c9133618744ec466388861104496842b2926198a3d6c60b082e1eb41de836b0c92190c95f494792aa110c220907f2116120c84b44558b8a19243218021002e11541dd894b0ea20e1c50791f5038a182c95f87ac923b00cc4a344558b8a4724010801708aa24741c383030ee24fda4a5c5c52392008400b891d8386258448e4455873a47242e28021002e271420b841b038625844a580170042070c22a902492c3110c223860b0e9e15f24aec3e10b4d253e2ec95e49297) (ReplayFast.packedGroup 6 0x29ce17f9568949b08e411e84172b35286e2ec94d8941b54742124a0187be543ca8449f7831e158a4f0c22101d204ca4dcc239047610644a149a98bf61e624afc76d14c1248e4af892312e5257e77889a9141925664af89f714420df44ac49938bfa518a4bac7990de618624a8c6d9132d250e07e82e8926f08ec11e83eb2ac6553c1ec492392a205844a141058c9618f411d82372ace1b5c15f40e78ffe006e522859d001a007c00d85ed01cd006e00d859d0c7a003400f864f030a16443998a73124624dc4c98a0d02b254244ba880527a2041442c89e114360bdca114937926e056c4d4c157135124de00a801f200a1c8c54a87af1bf226e40e18a3314ee274a491c923122e24dc0ab8cc28f4b08e400a801f047a0714a9681c8820b1ebc4dc401b8036043c2ce8239001a005411b877f0b321dec05082928037006c2f6859d001a007c073c59103160fcc215401b803616442ce89b9003e00340c28a7301ce3bc4804401b8036043c00f859d001a0614322863d002a193c2c885870b321ccc539847b0142119c0738ef11dde40143918a0081cf293454a8a0c80371674087800d002a006c30387a50c5a16642f580a101ce041408f4a738b3a3bcc4b947a58b3a181c087800d002a29cc28d80a10f4a1db43b592fc8f4b192c32287a494e7043c2cc85269373005400f860914e51e963d489b90f492626826907b06330c644c442db900a456cabf82da9e1b0ddc77d4f098c9618f48a083f30dae558a781c239047a47ea77fc3a701323eda77dd3bf2aed0b568ad880507ca55fc16a90b6914b08e40068015046e2294a5f4a959352398454a4ef78f5e38224edc3fb07fa276a77ac239047a10540df875706e53ba61fe89989373106c37449999dd239324c4c31b288925d611c8ef31dea1ebc4c485e12b6627ec4dc8a1b07f6180c4ba874506ea257c0c7819513ee4b645084989932626644c489b11c9a0f741be85df0e46553493f82f711de26548ee898e9deb007c0068185140e1c8c31e864f0a7e1ccc8084ef392a256cc4a14ef182b2056c4c94eef846e3bbc0ad8ef11ff612147fc4ef19eba3d6c7ab84831ebe1e043ba8f5906363d82777c923132601f4ab04eed85f610820d9c1b325b13bae1f195b09dd323ec430866292bf3ba41bc837712bd3ba64a8837b13f53b96006801f047a08dc19c83370e5e061a771c76b06d504460888f7c86d30eec1b4435785fe0d5a770c3772431025604a824905193b7e53293369db7144c58e4ed98a322ada76ac50d175d3b462fe960e9d9b0bbc51882e88fe7049c3f9861890db0d2c4364ec985de54f45324ec78022001c0734ec59d3e3542494c929043d3b0e181838506753b062ef88349d7f18244514ebd87f60bd49bc94629d7710648b74eb78a2a186a72bc41901fa08924cec60f1339177620c8e568b6317742d84eb381d64e224b6c60712d93abe07a800e9cff0fb42f693bd1cfe10aa755d15f29e628da754c5f91c6d3a961d1875e9d3702dc8c24e898bb637d2742d223001648a273fd5f91ca638ca73dc3e1280e109a73cc5fb0baa1f347264e7587c25322270c2a105d2463c27082b68f67181c3d984110f5125d61ef897503c139be0a688051aa139a68aa861c9cc30ff472cc3dd1e75395e304916f001e08a272ac3fd1ba10aae15582b107b126d618c89b48a8701bc2a14e538156010c0074e51a2be392e1dd82149bf31d446fc47cb80a21f2a723c07108ed38fe9799249276d38de2ea861682c735440b1881a9c5714bc2fc8562914717ac28f862c90db228c2af886c9c4b1af405684cc801f003c8b04545801e151270fc00f2bbd1d8e00787629c2f003ca9f433f801e0cfa708c00f249d348e00793fa8d5f003c3574c8d801e4d5a54fc00f27192a6e00795389533003c9204a93801e54ea544c00f1e6d2a16007957c913f003c44f4a79801e4fe2538c00f1c7d2996007935a8e0f003c3834a49801e4a2a521c00f26e528fe00792b2946f003c70848b1801e22c23a6c00f0e9928c600794c0944b003c7714755801e1d5250fc00f290105e6007817893b3003ca0a42c1801e0b024d6c00f25412646007925c8dcf003c9254651801e1942011c00f004519fe305874f0f4919ce035930e8b9b154c8f943d18bb217ec51241e9932227640f486a9007e0a3a0f4c9d90d5207a44d68e6483d307a41e845018ee20ce21e8c7890f0a1b9a1e1c52f04c7177ca1241e99d2626444ec826b04da287c1ea83cb05de19fc354803f052e0f441e18771067216ec216826303d24b7c0948215031216445184263801e0f2c4c883c3085a1e1c3c482390ca200fc1e88e930ee20ce44ec92a70b9a16ec4e28a310b3a1644131867300820284280846284c71aa41314a319d261e143db467f87860f2c3c2867e943f003c3c38789047209b4328878523411416020846283bf05040ef803d0a0927d647c880b0a7527be1bb957493b3276473f49df8f1219a436b49d98ef63a4a4e8c37b24fd271601f89c51d363a9418e8e1e938b48f418d831f1c4927066168d232b6636724dbcbd318c656cc64549b583a22de45a881a11705098e1318d1c8af70154af742638af6098a4d6ce850df239fa280c1290a0126463bf8e92931b36fc36f8cec86630cc466e4987825e52aa4aec03d00ce077c050494787f60f7c2ed8209100a)))) (q (q (ReplayFast.packedGroup 6 0x1bac346826503ea42b41618fe5021604ac0558109259601b495b403b80c6429432d804f00763dec381872b010a427a01dd0a5009e077c84f803b27224ce440c404fa14a1a4c11f825908fe122c24384831ef6427c843803100760104027939100ca20647f286eb03e900ee852823f04b23f14042847f0916120c7bd9087006200ec279804f1d8e4e542f883f30aa610aa042cfc50d26018c1208f7b005612d437588750d023f94161812b0156041c03690230caa1f7404244b58056196c18dc8192455090632d93310dd64dbc9798fe483bf077c0f5c7032149077e4758fe503be3f149b7881903d6421c25a92c721520a2c33084b320f200d412090070636155c85841df90f242b438190a50d2a1c0485490b50d761dbc25d90b110324aa2018c693025e04b47e28fe5006207d44149619104e133c84391e51c62228485240f183be401c07884518eea42c20efc69300c6077c413887325f211449294a93a1260a2c81192b120f12a3e2bd92492945230e80381df118529e63a5830b06d929c600384769487089c11285b51c9513be232846709de13942a785d0947f002c00381c8947304f41a581d1034928ae0fd89d92ba528961508dcc942357ec29d471187fa17ec3884a0f82c20f0a4f8c3df0b4d278e1f0881122aa456c42b88a7135e109c3808618914b0e1c45242ab807e0aaa4e6c40d1d4925061ee894092170fa4485465f83f2539a01bc0370cbd236e24688da86c70f141b149b986f249b24cac387141d263e243961292e7199caf64349878e0d224acc7af1bf113b62768e2492771b4c7954925894a4c2a12dc3ff22d908c6118825a9243037c53c4917a9e6460a48ad35d14e1244e2098a24914b104c54947a59ea253923d1c3cf2a810ab61ee82ac8f3f0e1c51f472b80624ec2335cf0b2a89192e334866a864b00fc1924575873e417a1eac39b29750d261ea8a42838705d47ec41b388221ec4178408fa56a3abc99b401b9c2a185a00ac015011e006a0b4c50f086d023e325863d07d6558c11d8237056e15d40474105847608f43c2841107b1023e11d823707d60adc05b95630d8e1a2c4c7808f05f2245a00dc015148a006c17b8a111241006e11b823b0206023c1f7863305ee023c1f782370476040c00d89a313e204140b489e2802b005452282391c8628cc3c295be802b070c1a4801506ea229200ac79f002a0eec1fa95630d8e11ca00ac79f03fe0d2420f823b046e179c00a86c7125623e4405881b016e0adc1f786331d06244a00ac23b04720bac0ff841f0036003400a801f046e0aec8a380b7030a06cc319881b101a23ec8b4871925221edc2c187a10f3a1cac11487a5072207223cfc64b0c7a08ec11b89a307e6558c15b857581ca1b5a27cd45710b10d2611d82370206268c11b83df069213e4a4c8501a77e216227cc9b913990d261ba82370476040c4dc841f0472005400f823d0692256478192850aea07121a4c37515290cbe20d83d883873bfc11b8f0913460f7c0e183751df60bec1c789248387006c4d182371dde245408282fb127605a4492410587be3c32081c3f31bd9039e78382d1288501e63d190af046e1e8c8248239077608ec073840f081a0adc0478f092ac6040c08284f909ea3f8c267908521360cbc03c85171241039e3d1823920b20eec00a801f01ce106c20e84170f3e42b4280897306920d4483b9021074e070a4b9c3f51442278c17b83e1084e21648ad8ef9228228aa280c7a30776039c3cf90ad082e106c11b9049047241641fa877f20ee0d24510899513c6006c77282f7147225cc31940e78f6e039c1ce8237047a14023d1ca8f0f4656fa047c64b0c7a08ec11b82b7011e558a547c237209a0eec32586450c7a003411d8015056e558c36b84f9099e037427a9089214201e423f848f09023df484a95c701410b660188de124550b3e19782d91fc60b3c7ea4a8b8bca5712526c387067104561ef83fb0bfa2904213811524f128ce2068936919b17ec4664a1587be4dfa508c2fb05f22792503c3fd2b3d1f9e1f187e693f7181c3d549db8a7a4f2a4e9c54f0ad926c628c96069307263c36f89b092ef1b7ca4e497387ce17649bf831f295d18ce48a89fa85ab1c8438e863282d3268c48a800d003e05a40e6837d02ae06141c88ff682d306cc2c18169047208f416a8751082e490c1c9836a85ab06cc16a859713050b5648a89a302d2276cae1801b083e08dc4bb885912e60e4c3db82d492ef24243cc85db07be1094213957f11521bec30c4169922a268c0b484151dea248c4b989770e6a274c4c183fd12121dca4e9ce610a7657ec54e4977847208f41b5837306ea063c0f0898302ae3b124b9c85910be2014444853b1bbe25da491c751149924560d9801b134608dc50a8915277e22a248ac5831bbe284216dd15b1df106ce4d18a8f140e56cc0d982da82d308e411e816885b7176c4918973227a3bac40283fb07ee22a44e98a331bbe3bd454541b3ab6608e41d382db2afe0ddc4548a330366377c54542dbab660f7c11c823d05b65264aba89d3122a28ca16dc3df046e0b6c42c4a8f8036268c50a95b3151d39be2f383df084e39bca57491385f6244a737c71910b239bc19e4eef87de3b9611e823719870ce434d83368037167420f801b073a107c00d8a9587de3b9253bc8050a7526664cc83b12ad1) (q (ReplayFast.packedGroup 6 0x340bc4237801a2762101c00d0581080600689ac83d700343284023801a008a02fc05f257904162da822880f31d3c7a1401f880e20ea00ac51d02710036784800d03d60fac05b95630d8e000408280151cca24dc51980790d16260a006c9a3148a00341ef8237002a1404213400d840208f40068a590812101c4e1913113c9003611e820104060fd4006823b003e0ffc200840313ca270c52c8ec904720054836904f0f3a0d3c014423d87ea49a2101c923144108061fa80151cca268c20f86450c7a193c11e8237002a4efc81e8e6310b2384421483190c6507d6363868a83d708ec11b92d683bf0fc43fc4199a426455c89d41238bce050a08ec5db13e1046e2228fba822f1b3c239411192aa111426b40f1880e26c2062c4070bb226c2043c5fd1d7902162ec91c71c99020e17f883281030fbc9a0407f8ada1742031c6cf0bc60ff473d4061883627ea02dc5d91cf50156125950c80a33f9c0888fc6809f094c691404d820203fc0118a9b14a900eeb0a8294806304f402c87b8805b016405187e8805300c48528029210e00b42488f7b091a427c2419093124a42b437c906a805b00b4835403589a208a2016c03b20b600c485286f9215a1a7c02a90a90d7600b417386e8805b00c485280350e06427c25090930d0a00a4843804d1ef600b49c98fe4807700c48528703213e00d401d84a1212501368358031214a1c0c84f84b9006b00d483588c70fb62304375804f212600a4843804d1ef600b401890a50f963f949d19295215a1a94237905a809f00a4843804d1ef600c4aac90a4806b00a48438031214a196494486ab212600c485286870069013601890a5009e424c342804d20b600a4843827b04fe412c83c80512c1a21244614051a046018401890a500523a84843404f806a0136014908700624294835804d1fca196497986eb11824e7a026d06b009a427c096852b0c5642d2026c03103d500ee0149087006242940438031214a018c97b403983ca3a12014c029007212c48524039807612ac01c403ba13e1c0c83540398052012c8358553281a00e2014c02920d500d6953905a805300c4852808500624294014904b00720134a5b402b85ce3b9a014c0291fca00c401a805121523dec015905b214a00ec849848b0e06015c84f93ab0df23f1485680ab0256150a01dc02b20b6429401d86a505ce4b0a01ad0a5007252a404240298062429402780291ef612bc0424029809e11fc014904b006242948038035273a1f2a02ac03100a31bfc852404f8052412c01890a5009e3dec02886ff21524b1c7e293ab00aa1be42458007215a4c24849404f808201540278fc480ab196c08980a305b21bfc26792a32151013e96380398dfe42a2014c031214a401c33d8039005e00a47e28f7b04f6416c979882d10ee013c849898f213e12bc45d403980723dec13d80391ef619ec01890a520b64bcc413882d0fc221dc0279093131e427c25791e71176133ca568fc4809f00c485286730d3a00ea01cc67b009a00c485290071d1a3a3c08b803903aa073c83c902304f2416c979882d0fb6020c0cc909f08fe122c27790930ade4eea01cc039009e0314849404f807211fc9db87d7245a045c33d86ff0102263c85490ad213e1aec1334039a76e1f5c9168e3f20b6479c95390930dfe263c85484f1213d00c63bd90b4805700c4849802b1ef600e484385cf214a02140158f7b0062424c01c90870b9e013a01cc03900aa427a01cc0391fca00ac7bd803121261bec85693a3095207aa02ac0391fca00ac7bd80312126128c027c925214a00ee37c90ac807300c4849802b1ef601ac01c811b213e249485691e30df2429201cc02b1ef600e4018909300d600ec84f870325b6429201dc02b1ef600ec7e2805b059a03a4018909300d609642528925130e04bc85682ed0d1a2ba441391e5096642a427a8aeb08962bbc2c293188077016c333802b1ef600c484982430226028c40c82d90dd61354346909f124a42b2015c031212600ac843804f214a0154247909f094600ec7f24055809e4294015908700aa00c4849803b1fca128c84f81230c61013e01890930dfe013c37c90a90586389c856402b80aa00c4849802b214a01fc34692f3215a3f949d180c589320216381909e805700c4849849d0cda1a5c02a802b1fca128c9d1909f215a048c346882d1c7656bc3ed90071d2e408a015c0312126127434b802b2b5e408c756878120f100ee166804f00764292027c07f0d0100ee03d823f009d00c611f803b0062013e3c095168063013c23f803b0d26018c04290870072120484f8031051641e4062882723ca4ddc22840c584ca07d49b682c31fca408c03292ff2451021601d869300c63a2c71884cf010a043c018909f0aa212c48589007006a0d8440c881d0dd61f8c13281f525f20b2c1628fe502523f14062820104060a2c83c834510a623ec3808790810b00ec336804f08fe0104233853f24520a2c2a884b1204641e48589007006a04f40e887f6809f00ec11f804f1ef6077c84f8085210e52a425682ba810b00ec0278f7b08d603c4549404f80761a4c031802b010a427c0278fc50e5604742348661151e0b0c85491e921590216015803b0d26018c43c8123215a15ec34a87d90fae479437584b304ca42a416192c2809f00ac01d84ad210e199c18d869300c6) (ReplayFast.packedGroup 6 0x10ec738847d1cd5136e2ea85ff087e10f49a94495881e0414993418d8d0a06344ee807b154617e42ef843f08761e6424a8ea9143a1cd445388930ac6063c0cb8a3d082a0e1c9ba418d831a273a23ec49b0b4106360c68a6108764adc23e9094892b10fc21d9437237a3aa20c6c7b10bbe10e421f818d0a9622344548ea9071506362ef879900f610fc21d843d031a27f450b83e10bf238dc9a988a711660ed444988610f9506361c585f9031a38da1c5c07b1505063621f843b087a229c4598893107e21842b183b5075e063c0cb81d1084a2654511407b80f62a1c2d9818d0f6610441c5876d28510e2e4d287d700f61254300854909b60e2c0ca89848717063403d84950a92180426d81a1147a102c0c787dd0bc207c42d9838b27720ef43f3836c89b71f742f081f109b5152630087dd0bc207c40c687e70f6512564e7807b150e06343ee843b2bf2063c2f08439087e1ecc39a8567112a22342a5815902c225bca248a0880f706343ee8439087e1f5c2ff856103e217843f0888b00f61a343bc854b0a92063c39c814d02c21c64afc89bf127a26ea03dc7d70bfe1f742b085e103e2177440887e1100616cc0c685990812376c03d89651e0255e4513942f140501ee2b084090fae17fc3ee85e103e217744088ddb0fc2222c43d81ff0fb2063421c843f0876125434687790a9601ec0c781a10e6a05343f483a503dd15864d286550bd61f8c3eb85ff0b661f640c687dd0b3210e421f84a1264e46e40a68659138e246c2b0854b12921a4c4484659831a19542f59327029a1f8c3eb87dd087210fc0f987e11116152a32ac7e30fae17fc2d9818d0fba19544cf85ed094215844e4868512d519563f187d70bfe06343ee8439087e19640f9865511022214449888f0fee17b4993814d0a951fde0c6843f0876262c4fb95f88cab1f6421c843d0ca919663eb85ff0fb219623f1c5df0fb91f663ee85df031a1ed42cc8a630a0e06343f192e5150e141c3f187d90fad15860c687dd087210fc21d932707da05349dc85608fb318b430485f7031a1f7421c843f087616743fb87d9264e0fb40a693e50ac3152c44588930fc215840f98739137d1f664c5894503e61f623fbc18d0fba07c43fb877909b6102c1c693e50e6a063cac947f7887210fc21e81f1109e1de444787390a9605644ad47e9831a1f744a2895b02c2378c4a947e78e6a1de23f1c5eb0a1629aa3f0c43f087a17fc41f47dd8b2229ea3ecc19509b51de621f843b0ef11f5e2c38a7e8d1b17fc26d418d831a291a2d9c18d0f6a291a26dc43f08761a320ccc0f502f228620c6c59d031a4ffc4b785b309b61f5c2f5851f12da16440cc89b28b67161c1fe93ff0b2226940f885e70dd616cc2ff8a8c8faf267c2c886eb14dd1f2e2b181d1084906663758a96831b24cc2cc87d705f616740c6879314c625bc03e81990f9628bc1bd87d301d23aec4f6810b0dbe41a23e5c6090b3210eca3d841529e611dc84a862b2115066626d8a6b05f61f2c4e78aa113da066451787dd0fb245044d247dda3ba215a0c6c2fb0b3a1f7454386070f5e50c42c38a2f038e1f844b7818d14fd1f864a489d7032e404a3eec59905f610ec54387af1dee4adc9dd90c88fb308344e747d78a2e298a349c87d0d25119623a84770c6a001c23247cb8c06273a3cfc86103c112b61f9913f019a10ac06f84ac8f3310e421f8e4d0e4648ea3bcc5dd272d1d8e95b891723d6482a349c439087601f424a464b887210f4349418d8c02192c0c695b88e9b1ebc90b44db8b3210e421e86cf0bc60f8477c88f7110e1d3426d475594e2118a3a6c50b14c51cae1bd8a008d270f842f186928dd710e421f86ab8bc205643bc95088d4b0c0ca7146938d9e4f3477c468d8bba22542b14687900a53f2342c60103e610fc21e8ec1112a192a340c2fb0cf7178c3678e7a8ce71b1c8da4667948e19860d98a7e8cb310e421f843d0bc620fc44086558d9e136a328c6cf125516ce21f843d0b6620f4a058861120e508c37a87988c9f4f64427464b887e10ec0ca85628c8b1c648ad8a1a8c7b099411646338c664414242911a8c67124424590f28c63371462595b31a7d039e8aa915101cd18a626b91bb0fcd0d5e74192c906ad177621e843f1069173e209945a8b8b0f9cae745859c9a098c47c85ab111238da2bdc3e11e4e53622b7c07111a5046e23f933b01690446088811a8aaf010cadd81868aa318241a282288a8b1ab412391470c9621bc152872903d513c62788f508a0323b470044d78bae203a26ac2a7016913460118185031603349ac44bb87e60852179c3c505e512e642f888910ae45441fe85fb0bb225d402d44b58836469a259c0fd05d9013602684b3168205845d444b382ae056c613404d97f22df40ac8d1e801b003402644b1801a28aa047c00d011d12be0068e52895b00342ee44a9801a3b7a252c00d1d5512860068e7e893b003441c4499801a205a23fc00d0b8911c60068628802f003400b400f801a003a237c00d0a8911ae0068e1e88d300343b14451801a11c219fc00d067d11160068c8c869f003454f4345801a2a6a18dc00d15310c6600688a485b3003454442cb801a2a12162c00d113d0b06006892084cf003448a4265801a2992129c00d0f3d090e0068a36848300343a6423d801a244a11dc00d0ea908e60068a1e82f3))) (q (ReplayFast.packedGroup 6 0x176461d886f10ea33ec2fd85190ac521d6798885f1112146441c486f9b1a03c466b40afa66e4adc20e860f0bb207e491780af23d60204427cced1a620fe477548499b7a47245958849139a14641f58c3b11a222a441c4849861621243d892170c1e562ca9192110f0a213c20781f9292e1b041f593d325c6310c187484f8f62242a424c30b17762cac424884f228214644378cfb1a7a36cc17c83e5131a4fb2437c5fb10de32ec672887387ca583a437c5d90c85213e28c85d9109e312469e8de51071213e2fd8619115220143218bef0a7632ea424c5190732103c3af8c3b107222a4402915b107b206c6a89169125620ee05b814d0e321b1c76e48398bb218642fd8dbe861736f459585d9193e17f4185482986f648e240ec3f718ed0c2e18583fb102f0f84498430b861635fa3fcc67919ad021e1f080868fd3251c08a811302425232185cdbd23921fa4595830b102e1fe45e3481786161fa45959315071a17643fc8d690a3237a23fcc5d90fef14646ec47e996560c2c8e485d92b8632ac28c83eb0ff218645ed87e791a222a2185cb2b23920c2a3f1c4110f6250ca185d5c306161f844079141102e1fa4453915522a23b3caaa87e31c0e33940c787352c1e378c1f28cba8fc3316c0628caa8617570c185880f0fee17645508bef0a32480c30c8735114e22a48aa88052aaa1f8c741818f0fc10c2e5ed8cab0bce1f9a155d18f056e138418582aa902f19e45b9480f8cf233ea3fcc7e91152456c3fc83e526c631a23fccef92282325a3fbcaa116e51fa62ec85fb10d11f9e0788c5a8fc73b3c9ef8cca8fc3378c65d47dd874640a23e5c7b111711e662f693bd0856010c375c4150aa202ac8b7468da9e25104055831a88630fb4218438988160e243af468587de091c1818cc28ccf0ff417b91450cc919860a3864a89730bdc25c84fa8c9f0bdc1fc920c8c9701cc0e4456387ce1714503843f8dea14d221ec059087303b41c5c80522b601ec1f385e71aa2082477c813d005e4dc21a6c40903e645548a8834d109905c61f082f7086901ee3258a87071629ec21c856312de05c452d807a8873193c523438b8b0601ee03d838b0bb607c421f843d26a610e41c545318a6207aa0b8c1710715193e327838b00f6176c21f843d03e24d4c2fc86608cab0264099464f950e192e1c585fb00f610fc21e947f1152232a2bdc72f1279158e375807a8ac31a4c8af453787be068430089288a6314dc96644f99e8614c4307864b0f79137636784af85ee39ea24dc40f0c1a12bc313421787e6036410b422d8c1a08e4116446989f2198a21dc41d011d10e62fc8a7e81b7286406d85f301c205942b043cb8bb224c218fc3770af5041630685310be207dc113915f1ca208e41e592f080f704144d2807b071629fc18f858d12dd0c7e53f85d90bf610e421f843b087a137432793530c2e0ebc454915b0f1e158c8dc8e6b1ce2126c33591e71cb64df42348e19063e26ea2b1c5d90c2e22b443e84390876158c234891b290a162c4e34563829a158c21c843b1cd639c42a9849b12725214533464f948e176421f85fb087a4d4c1d783d1076a481437a87c68ac710e421f856288d3183421c843b0c4e103cb0580ab045211a4023857320f9192e2be8581274512be25782288b530fdc00d45a3883a1d74a6e407b934a0414543807b0ccd137621f843d03e617f49a9407b80f62a0c26e850d0c9513768a08a6a831b217c44486ee82e305c44e741758a7206dc0b5932282e317f43464105934a0414342818d02e20e2c49985a3148e17e421f843d07c24d4c1da893082e301ec54181711266168c53585f92c1602dc21c843d09b905c61c5817502e2168c21c843f087610f42fc93531cd61f2c738418d820a063406c945e8b4701ec2ec85e314e9098e04c81ee831b04143cc818d0ba6168c2d485d922e6193a0c6c7d902ca05c40a68439087e06342a5888b112603640b9807b04c6195450b426382e605940b8814d087638ac0c782630ef31a4c521418d80f62a444ea86930ef24cdc51a8a970e7206323ecc0d90faf0fcc10747998f3204123e5c49b08c51e666f8860103e61a34327c07b1522193c50b4561842a0eec34982251ca206ac2b0831a8d2703e43494779a8ee11bc349c0f50045098e21f89d504c626ea342c68502091a360f9843d087e17649a946858b2e29ec1c585f926ba038421c843b1412193c3918e6b1ce23a1c33b939a8cb3106413282248cab177c3cc464f887210fc21e85df0e46193a2b1c5d50a96223491a449586364ada082c10512dd11f61f6934c823711bc20a85f1044a457c0da85c108fe046c2d9446f81f251d20c6c5f9087e10eca1b87790f9e0ed4a294105934a156c1c585f90ac606340828a47087210fc21e85d907c24d4c237847d1cd607442a98e1888df10fc21e801b076a4d4a082c3ed032a063c082842b0be212544ea4105832a273c0c78195020a0fb40cb93250caa11bc9f38a34820b0fb40bf804313aa0854207810489bb143c30b8e2909b919560c7801300e201bc32a818b121a28d232ac4390876154c83e4563871610ec21f85f90ac61f3c45585dc8bc3066499b45dd8bb2185a2d9c17925a9159e3db825c8ac3170408d419981f206622a4c3ed081e12920c6c18d0715136e0359595246d06360c684db0a7e156c23ec07b0872) (q (ReplayFast.packedGroup 6 0x23b66b1889f1b7523ae15082b691c71edc8ef48dd814248a40328226919b0f1ca798990918f143c6b948c38baa175c64a48c18a1e324a45cc99107b122d615b82bb0cd24f12452ce2d0c1a103c11481b70c4e103ca7983f3020e4ed400484d12c15228602482be913f0de453947d58bfa1f544c948958e6a4532440c013000e062a429c269071e4032424c66105d11f0e49d81ea8e27037c01145af8ff600121b2c74705b1033e3de80cf06890c2e0ad81da82431c4c0a4853c82270decae2407b80e621d2031c30b110201ec0318b2b02260be471e8cf8822722040318b2b0f862124440807b00c62cac4b883eb06ca227c08993e90b5d044e2fe85d908123f5c40d8121022655b2424cdbd00c6220471e88811092018c4b888809093018c03d8b2b2282084c4248519113e17f430c88a7115245548ad946310a633cc3678e4d0f1632ec38c83a11129227e17c8c5a91370f84abf9498912b05cc980479f915222ccabf879e912353f48dd84d69117106415083f310d200d432c82650636238c8af4035834e059401a488180f62cac17d8d7e90ef0f8c1044115822a251a427c6c7292121262ef85e31b5501ee03d830b8b3a018a03dc30b083e01ea185cdbd061635fc59585d907c21464b028c9e861721246bf8b2b0bb20f8428c830a9093018c4278d7f10920fdc6af886f835a1d4422a484f9b7a213c6bf486987e6498a429cc9713263392427c84907f233b2424cb2b07c20634213435584620d5200fc6df003d203e28786cf119901ee03d8d7f00c62cac407825d0f62371c1d2840d07d6466c3af8ca90766311a407c0630f862caa3fcc7b310911fde1f6944e8f8717641d2840d07d610cc8cd875f0f62570c3e187e191a222a443447c397b61fdc624468d900a453a05fc5fd193d01ee03d8d7f017e018c5958e410d190d7e3e18850817f018c05f810b131a41a205fc40f0f62183cac5921706be525c91793b50c6e1afc00483b90b3e119c87a407b80c62cac05f807a8b1f1ba47a140bf9656018c05f858f0d1b16bc44087e1195116be6e3880f1955163e4d387b104ba0d94448867911150d965f7867917b502fe03183a516560faca7487b10a5249f4085898d213501ee6c58cd71aee17643fc82e310de320460e8785083a07e430783f3239a459c8af82291b0a351c074868d07fe10d468a86d907ca393417f8f432c1e23ec1b285af265a214a031cbbb165602bc05f807b00c6213c1f0889b0b1e225486286d910ee215c8bf4877a2a236fca218c9e8b1f450461d82fb03f2179c0a1858f07fa094c69e458f8bce050c1f0842710b22014a848db70b1e07a443b489b817e2cac17d80af017e213c44d83fd07ee35a244dc0af00c602fc8a083e1084e21644028c3b2a1216446db481d8f0e47da092c2a11e3d018e05f8063015e0494595889505f6207244ac3fd07f632aa092c125165520761f0842710b2456c77c8da4824b181c3d7812489430fec40e412589423692031c0af00f612b405f884f16560bec031812507fa53346d244ad8bda12b2427cb2b06af0bec3d7906c80c730cc0318c4880f70d5c05f8ced228230ec2f38b2b05ea0fe47988e7b295e21643638719100a55946a880b7029a3b74427403180f600c2016c07b00590b5603d82d482c701ec0b1488780f63b4a3e4c07b0f9108c603d82308f8301ec3e0400580f600123dcc07b0f71000e03d800290a301ec428484980f6226a3f5c07b11b91f1603d88b48f6701ec3e2451185460d121abc0bf015e2cac1ab82e31b490d5e1f08b2b06ae0bec28886070f6514461f082fb0a221ece424885922b63be46728db3126a325a288c9590f5e12846728d57192e0fe427d81931d65128617d83e10bc61b3c9f68e7b0db20fd43d543579876182459585ed07e608549da841d131a0f8417d93ed1b4902fe5dd84a11afe02bc61d80bf0b2236dc9b195b31a6102fe05f80af16561ed41ab91c90212042c4c68c9f0fd63fba1abc7b50bd62cac3048e332bf2242c288806d0b2218b4083810b131a062428d800920060284026807d1ef104460888954817f2cac61d80af017e179c443888b0766049430387b32b1a1cd41718d570802064c1ab93631a5102fe5958c3b015e224405f8aa1110e222a05fcc3b017e02ba092c2e31b6502fe59588910f6a221c44580eb017e1ecc94986072b1a04247e9819305c6355a05fc125017e36ca448c2e319c9222e1718c96910f1ed4485859103124024442c15702b234da288c7b30eda10ca21ac6cf0a220be421a8705075a0ea48b144a1894235fc0578c9f07da1ed49f281c7267e4092440caa119d91fae0758cec824b36cc2888cfb1b660be42f186cf024916b69ca87bf11fd049607581250fd61fb48aa88830b5a518a3ccc3f10f31128605784a11afd21ee2f38e82815f02bc6de48499e62508c67d430b940e36fa057cb2b0a322124057830b16560bec3e38dbf16560bec43d83e10bb21b3c21a8e7b0db20fdc7a187511abd21ee8a08da4909321246bf487984ca033a057c0af177520e645488b32afe4d1a057c8490bb22cac18581f910721e14307841d256e53cc0578c3b1afe21d417d81431a6121d6a25917d039102be424830b165620e461d80af1afd20e60fc87b71d2621d428c8d7f187620e445488b3100a218429d890f1abe21de8be8d3090eb) (ReplayFast.packedGroup 6 0xb643968255056a0fbc30889ad0a5641148d2874f0f260c442ad86770052427483f870b12e62064044873d0d061dec84b49ad8a2a35ba4d2d5ff120d268e71b91bb1c01267e08483611fbd16162c28939856a2c4a2c2c5830b1a162c2c2436186c231fa2c2c5190c221edc49c82b50c36229c8aa858518fd24e615a80e70c224cdc95b92570a3214ac90d89391ffa30546b881591731262e30887b68ddf0c0c1c38e04856b1bbc2c5898b0c223b6c15a498b8b1600dc2c687490dde0fbc308877f0f6e182c76d852b1cee41cc55b837b160e0c0ca6b8417103e4f249e986e692bb2c1caf28ae091ab0fdc1fc8ae48fd34a7c90d47a587c2583a33bc4610cee1e92377c58312ba184437788d50bb61fa41ef8037031a262c3db8e9104a645fc4c7c3fd07ee31ea4c5c7490542481c36c82d904aa262c36a91469317176c3f483df217a324a4c1c3f716cd25be1fe83f919e11bbe4ae88d507be176c4b789830dde22a440295090a320bec2c68a07177d260e46b8dba92df00dc35283ef03f21064150925b0f0a4cdc903832f2896040407f82d9275a013c132914722e20a46334829092cf0fdc1fc8cc692c308e495b495d91aa163437788a911662014430913d12ba05647988b6e92bb3cc467548d58dde22cc43088a922b600dc07385d907de3cc44d78beb0d8e091ca86486785ea258201bc58b01ce00dc57e8ac92b66160c59440378b0600da08ac2fb022900de073895d006d195e241909486c303ac66940378c22039c2ad852b21421edc3c9874f00522354267858d0ef61dc40c49097213a3ff432b86830e161cf446f886723ca00dc1b0907f2706411246ac61101ce14ac85087b70e9e00a43c9855b0b1a1dec3b8877f0312425c84e90731ffa1a0c385831d0e7a237c8f288d506c24b9c82291e720fd25962fd95e892bb14546128d1d2b66365249cc74f266e3d0c9d18a5b2116282c84b88f70916472c7b949378c32247e45488b310c2226a436c86d166523de84590970906122c83f80411ee5239e02092a2918b44a4378912c913b2b14abc8af690db2b34ad98b00905f20bc436848313cd21b684684911ee120be83e908109163dba412c93901a2008a012c02515962ae40ab8afe8a4b42847fe905520361dec3b8877f212e4274412907288571434590432f8f0a0a8419740e78b1a039a1b8c6cf135d039e2c183710a4a039c8a086110a52182c3c9855b0e9e00a42c58edb203642843b8877b0efe427484b90730e161a0c39e88e7113a20bc46292d120aa4a9c2be908b08565834aa2907e8faf0af415d804913210dc60c785250c221f5c8a0852906e2162c2b98edb12ba21b21b8c611228214a4073874f005214941f9820f01be162c2b98edb272a48a48508ffd1ee6422c83f87710efe121484e837120e51f5e07383f303ee382420e81b7126a06f42c58a0b0efe1f5c47b817d13220ca415b48f792ba06fc0db818b12420124a93430f8c6a0c3a3ebc9350fad0c3e31c8637061e4882436c7bf21163dcc83f861b090a229c5878e6915ad14962c185248e0b17f4a45468f8a5219f628c90a08a4b039c3a7879307e618442ad858b0cfa15cc8a08029126e1494850908b0ee21dec347909d212e1c2c39e889d118a583483f87bf272a083a33ec58b01ce1d3c3c986110ab619f49539141005224dc29290552142406c1a8877b0efe18bc84b907311ce20bc968467d8b16039c38280e5272a18442c58525126e1d3c33e901b20fe422c01487710ef61dfc347909d212e41cc385848310d91c16305874f12ca15f235fc6bf016213322c2c99319a50b6e36782f90e09039e47b82db01ce160c2c6858481cf0b6c47b89671316160c2ec855b0b1a039a32ec3fd114e491445940e787fa17ec6fa8e55240a229c45488b30d12456c430942307c2260c1e894d912de039c00d83430d6a197438583750e86295c46f891f0fd5262e2c1896705b623dc2ec898a93070f841fe85fb1bea006c4c188b310c225d24c5c3e107fa17ec1f9858d1bea39541e8801b11661cd4363837510c225d44c1951b037e538c1b7806f079a0c2438982bc93072c2473c8af492eb243c1bb8aac92cf17ec16d858b11ee45042ec8b0f1622142430c88a922b6160c4b342db8b1623dc8a0897516322c9c58f83e10a12186c16d88a892eb25d44c149858e32397a4c1c58b2282160caa288f7162a2c3c588844b0a121844292907e92eb17646fa88a922b653644b589ae8d4b0e1c35242d785ae029c1af496f95ba3934568496b8d8e1c644574967962a393457b49658b6e12ea2c2cabb16662c040ad8b330b0a2c024adc5fb10e525561e68ed686e70c0c1b946d38daa1b4c0f549399272008a4a9c3fd0cc525263b8877f06750ca601f8328928f3e7c46d8a7d21d124d60668934928b25145cb8377170d18f620c863c928b0dec1be8d0c91db23b469a493d82b61612319c63312cd1cce31a87329273264497d49378a2a143c6c8493581be08e2499c5b901692486150892092470e44146492187e64ae248ac2a1230a0234a818914811b0e6c123808d28c9246e1ee89ee8e2703343894915819a008a215c3f30b6e14e425d842b01be062a489cd4322fa334a486c50f1b51000e8a88e0722aa187450d89af2a6a1c2c32e95530005242e6ba8e4d1a1d19f633e90a091ef4504308851911c5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22a44599155100a456c430821f0cc61a945f0831329b20e1c1818984889f176462f8bcb07fa17ec7758619189a22a44598861089d02ee5bb8b4f07f617f45b6894d1672175c4b28619291a229c45488b322aa2014430821f227a55940f0813d00b228e401780bb0b5d1fe666983238bb2190c191444f87de27f40f0432386460704047896f089d1a961ef913d03a25262227c3f90d4a326a191c5d906451136227844d0ff10c8e19181c1838224cc2fe83fb1412176430c88a7115222cc8aa915b10c2087c0c78a171bd6198c2238cc5132a32d250bc5fd0bb21864454915b088e2db2504c933038217644b7c5fd0c32259e459886109f5258609e802c9267023c649808f18ae07041b9c2f707f20dca352c2f706e71b3c02d41c1811e17640e08cd116d231442fe8619114e45549098cc10bfa583c43983a91962087c0c78994847321cc5bd41c18bb2023c0df8619114e45540e08c7f080a087c6b9818f10e6265468841c18bb2023c0df8619114e455411c8b9c82fb07dc20b875d0c16535c3c28303268205f40b595f713221a7c0e0837285932f447418c608473350c9098c7e837f17f463f4171826e426c74e9054811f24cc0b8808f037e33a42ec8b6d07fa17ec30c88b310c2198c4878cb50d4a33120dfc3f9175e36a42fd85d90c3222a4459915b10c226bca6c86630d8e1c644578d24811f10743c2817103f200dc4b08baf04720fcc0ba92b7041e01e4a3d81b7037e023a11ccc2f0a02160c6d14171926605c401b941728f60b24ae6947b02ea175c11c88ed0bf6186445988610cc6243c68242c9806e39242dd83f301b2083ca3d817503f2107495b808f00f206dc0dfc049061e256a0b8c1710bae06fc5b7896f19e22fac2fd8501059218620dfc1bf12ce30fc1f08a038bf64ea24b3c3f90bae3bac28082c90c3217ec69a86a51ac60dec5458473016e21c2164ceeb07be22a4459915b10c226bc21286c706ea56d42c18d2e837f0fe42eb8bbf059217ec3638e7482e305c45f58b6f0a0233ac0df8967198e0dec08b417182e201e24fec3750d190c4e4878be285932d145df81f107be17ec29a8a070c320b2445388a9116621344028861227a559421280b70626188c5c049fb942a05646dd49f78c862efa4f8c3df2ae924ce4f889331b0617ec01b941702ea0212499c9f1173a24cc15a49f1973a306428085831af9258606a80c912c10c8e3218d8284731834191810501f203d412185b30776034c11c8228864705d4a3d8323171e0ddc5c04323971e2e045dc872305fe0fcc06c942d064505c636c817093df08dc8c241058be2183408280d31ca124ce0ba947b0c1a107499b92b729e603d40db847f0b6635f46a1889f1a2102166be80851a2105d630681751266034c06386930472089a499c60d02ea27b43bc82390d2624ca4f6c3f102fa083a4f5cb270dbe2baa4f3caed0dbe2cba499d15f078e24cc72849e58e921cb40f549dd8efe1dec14749d987c2006a27cc8d1158506fe0df875d09f10ad601b94f905691a368ad868c92bb257455d49d7848e3ac44eb828f00d2385c066893893af00f433a917093ab0f9cb0747338e661e0a346d3fd0d1919de2eb867690d71b7c43548b98dbe252a40cc5130c851c564d28e448a571c5445c42b5856a00dc1f583a3085a103c08442b58b16206401b82b507d610b420886111db614ac0858aed21363f7c168906486c31434593435b854209d41b0835a939f4804ab849c987420a524e3c2a1040a0a848d2826b05b2568441249c384e615524dfc325056d26ee30594d69063091c3eac6752309161640d8b388a5b0af429986d689a313442c24525994603ac67842b5856a20c401b43618f0e1b4c49642b5806e1dfc98a82b5006e16342c589bb0a5a0fac3bf842d07ea0f1c1e293e70b061dec3b881b30c22397c0c48361040a48a405080690a3214ac29243618312176414b82952706470441787d506c201341968ff7126b074c7aa452d8c2214b4717893520ca4cd4a85925e937700dc3bf83eb1367103c216406580de019414a45c18b6a170428149b18a0e1c124d6c6352691232e8aa88a71195262e865897322461be489549738dea1bfc892482383f6208a4add3c7057524e61239361230924d67a98fb91d8e52aa452cb6f01d62d6a418c43310330e8c01b44d18c36229c8aa84d10bfa484c657893d199113462688c588fab318c6458e79192116165b88b651cf22dda1b0cb7d175a39e45d442bf8da60afa15ad1410c2214a428c82b50bb200dc9b181b302160e641f5858d27ce10b4207858516de0d8462b42b5a28200dc4e682b48e7b2e1c347c873176d0ad615a80370366184428c8529021604247ef909b0d1e19f42fe8cb710e63382347c0eb0cad1a0e011871301690d862fe8619114e45541b0467d98be31344ad8c548b0b14642c282f9219e195e36f8ca28b0b17643ea44d1989a24f45a74361a426331a15ac03707d618342078e2d045253cc49a81b72c16134402488eb114a00da12ac5db13d500de2c1803681cf195c8534037856a2c4c12a858501ce00dc418867c81cf24e412a82b501ce0d842c685190bb2186c45488050d06190c5f28cd51c022da2341cd89184238045d243619c1204241b08fe68cef1434321458584aa184434742558b060ad4589898b0b1600dc2c292070e92) (ReplayFast.packedGroup 6 0xf5e12983d712c900de01b82b4943b144c30d45b18bfa20a2234c37d143900de01b8347006e28842d88003054203641f982bd0d8e1aec51385d91d4e11a41bd91851a05289e1fb83fb18e5288e2ec95e51a81288615a8037144216c4001841901fa54840de81b7031e546c150823705d209648c28d25055a3552510c5b1000630bc64986ed87be176c2fe83fb0c2e006c376832c8b6316c40018d72943f3a0c6874a1d86f6340a2d8c0370b620d1c15a45b1800616c401b89cd0006324c01b8003076630ba50bcd030a763022506cbd51d063192185c379061528261fb8680931f19445fb400380060ad2486c24d052d18362fd8d828007000c30681ed006d021604e81388007000c0428b5a847309ec0984003856a00dc2eb808500063b542fe86191152456c0d992070dc2192411c83ef06e2243211cced50366175c2fe86191152456c1b882388007263c2fe80850bae000c5d289f79c2622a48ad83708007021476a80850006263e0428bbf131e229c01b840d054256424c7c5fd0bae3b5430c40038ab6175c001493387be1972486c8d1167d000e20487050bfa186445391552aaa016445988611152456c47280031739021604282b491db09a4149421d84d251741b5818f043a0d8a36bc41324a1021604289328c930fcc06c918f0dae0fcc15080d90a6502162eb88a922b60dc4042898e82ff05fc0b6833181ee03ec01140858bfa384c0428331006e22cc430864907f6198c2fe88a722aa484c15080d9230a3412324c08511da17f448688a6810b17f47098085006e229c8aa86490c390aae20981f707e60a8406c82ab239d27d61c88269013a563a042c33111da00dc2c185fd03ee023c12980848d770fcc15080d9231e14cc36b86bb218927a64398d1093b324f46be4649831e19224e0cc19137f22a44c8d15b0ca10cc619889338a1a186a198c9331152456c198498f91da31fa4b2c387093924ce47685fd1c26175c454915b06e2194460c42c9900a2f44a4a82c8921b45549098d4291ef0eec46848ed806e273401b81b311da23dc5ef85fb2c1e4d8c16648f78bfa06cc20682a126c623dc4398c0291ef17f4ac888a71c2523b647681b326c627542fd899913ea31b2476c3e71da1220e45388a922aa20149098e831a191c7e05b871e8cfb0fb406c941727ce19f41cc875f078e461233ecca718da227c63d42d18bf64fac3ca40378cfa0b442d880368cfb0b44670866b8bb221aa313ccb51d062fa22d8c1b31b510b4628682d10569137e93b820e89a317ec65143318ca22f5a168c58b066105c683282d102e10cc6268803709be06cc308861b0b6206cc207860d0c4e08a40db89650a46042c3bd85730d26426c47b83308b6322a48ad867d0ca21b3c1cc8bcb246203642a4c719127113462eb85fd043200dc26f81b309a22ddc4398929229232fa268c219006e137c0d985b10a92160c268866b0bae17f430c88a722a2510c8aa82190c22148c486833120fe112c49945498bae17f430c88a922b6229c8aa86510a9116c62eb85fd0c32229c01b840b071a263c9e0454997c64f7c59c44df806e06cc30d88a9110622344df85490732276447681751e16324465386cf089616c426f8719016e24e2476c39907d206cc216915b081e25ba2a4c9bf1322186c454915b006e06cc4ec89c1133218342a488ec938306cc3088955081e18343138229036e2594291877b0b0615cc34988f7138126fe4c88037036626fc1cc89e90ebe0f1c4f8c0d9230927a630d88a922b6175c4ec865112e527662eb8642937f175c321873d8bfa175c39e95e510e634324aac95516c523b64768bbe932300dca3d81b31322452430d88a922b6175c3218999ab6e31b24c8c03708161d5c1c685d72a56063c1b6898f877a4f9a4b9cc132bca2d320b8c0e902e24192166c3e7059925be3288bde8d871b0c26642cd87ca2f320b8c2cd02e1259629190a092ab2f7c4bc8c6c926731649ef8cc88d871b0c1ec490d8bae2432494cccf2bca317a486c9f716dd1bb60e886ec918f231c58945258a4a2cba341c9910d0514de20085368a8b0e742a248df86fa2662443c70112e510ae28c8eda86671464215432986660ca2429c3ef12a91fe620988528fd70fbca0d4551882a15423f1c3fb131d136e15a8062893f127c26d474387d21f8a38fd31505421034ae983eb137d1c2e1ef8efa84b7107412d46d187be2832365c3fb12510b0615982c08d4b24b48d545af87f60cb224ec3ef0939099e0fb8266889f0fe41fb8cc486470fe41fe83fb18bd00de01b858b01790c4e2ec89d88603243459741c18bb60f7c00d419186f627c205dc1570e89023e2868d72806f023c2ad81c106461fe42ec80bb062600dc22785d912ca14d434485fd0c32229c8aa92131152456c2ad8583032227a467189af29b21ad438f870b110e520a0c8c5d912ca14d434483fb0bfa18644539155043e064445988610cc6484c454915b03e6156c1f089af29b21b2c368870b0e86237c18087eb04662132227c3fb0bb217f430c88b310c2198c4539155242622a48ad8ccf197e0c0ca6c95350e320dd472f40378bb2317c1fe85fb0c3222a4459915b10c200dc06c89af0cc61b1c3118c4c86272ddc5a783fd0bf614d4a468619114e22a4459915522b6218410f8059000502ee2ec80bb089e17f41fd8619114e)) (q (ReplayFast.packedGroup 6 0xce49e993c9065208ec2884057800601ec02b80810e4a183c03181ed017d020602b80030bae1aa404042db8bf2185a164c3f301b22552160c823004509de20e81f90f0a0a84a2580fd22fa1ef432582e883030fe433140bf86e633b2040c0bf0f49015e03d80570302043c26d85f90bae143c30a895d1152456c20e81f90f0a000c04083f304ee0a841978e350592512c383839d116e461435882c08593043c26d85f913d109de2fc8cd30bae143c30a88ad0fa20b6c36c8e348103183c20e81f90f0a24a499b92b729e6020443a810681030a8c04091ea84a3091c4c2418180ae043c0c0867d00f61e14287810f0c2214a44cf8e77058631fc2eb850f0bf2185445391551e02244c4f44181821e01ec28786110f62477a0adc25105b104fe4428bff02b6310202bc5d70006248418589730592220c0318b030bf2185c45388a9115622cc446915b10021b3c77c878b07560ebc38c88fd1126065c2fc89270bae05340c081d9162a14bc71582770e36152c41f813f00ae1cec26084c30899220e1f7807b000603644418955a56e4cdc51f8203041d220e00180d90bae25542fc86171152456c2eb86cf0f161c641ce893885932484185897300f61e142eb800305922c0caf28ad503f2107430792b729e647ac43a922e859301ec00182c9256e10740fc8785131e0a8407e8882931f0fbc42e8247073a2616913828c85930fbc2eb8003130a023c30d88a9131e5794164498f91a230124c2c5d712aa17e430b88a922b626124aac5d70a1a25524b9c74300f525be25b85228617248403d85d7000625744b783f31afe17e430b88ab100225cc5818af7032e57941858ad5162a107430784a492e7175c2fc86171152456c26f8d432bca56dc63044df81b20fcc95b9417147e137a490c9731242000c6bf85d70bf2185c454915b06060fbc12386cf0f161c6452643b7a2b620141db49858bae19445f2803717a125ce8a4892092df35fc2eb85f90c2e22a48ad8928924301ec00189210bf227a44aed1c900f524a6adb898e92434e2c6bf48e384ca3b32407c3230cc51cf61818383048e0cdca988e5e8d0f0c24490826514490d3e06c8383048e461433a82a3069e022c137941280f71a1c0018dbf0e4a01ea354c5f913ed1a1e2fd87a500f514462888eca89f3456c4c28a1a89af0dd42e7407b89f2360c001807b09f2018c58984d7114e45446fe8d4300f613e4001868716261aa44078cd30e1324840068a24831749dcad1818a8d53175c51780628d0f175c001807b09f2018c51094790c2e229c4549151100a37f4343850f0c22238a343c5d7158a2b545818e8303f214343218af704a62b9a2aac3ef0ddd13e603d84f90006155403185f90bae185c45488ad22b61f44343873d07324d8c1c489510a1e175c49486cf05f21e2c38487190d52275a39ec73d12a3103c752473d8bae17e430b83891152456c39e89988d0f175c001855500c60fb438f8b010d0e0e644d9471f8bf221ca2aac5550a1e175c26d85f90c2a22a440294fd187d15560018acd0aaa2caa343d14912b913e603d868709f1159639c85648d0f53e4343850f0006018c2eb85fb0c2e229c8a88dfd0712190c66346878006018c2eb85fb0c2e229c8a88dfd07122c1a27cc07b09f1170e30b8687115113e6286867d0bf6175c30988a722a237f445483eb287e1c7c27c889126c6170a38fc5d70e3e22443218be28e3f190c57245c38bf6170a33ec00300c50ea61c6931480f701ec1d48d83000619f41c4871e8cfb000c4e685d7071214344a88929006e19f24a8ccab1bd235a21d4c5d7000617ec1d489510a1a35fc30988a722a228d24aacc811bd2351a4a8c3a90bf601ec2eb800312a2023c30988a722a2391466980fd055525462eb8a2f0a1a17ec2eb8c810812480c70986430e0a239439a88a719ae03a436c91552aaa063c8cb471f881e0364724960b0b6a1d7ca7991ed04510ea603d83ed0bf6175c00183a9071214347098643114e22ac8a888010e3e37f466381ed1cae49642da818f06ea45dc993471f8a1a175c32183ed19da07b472b92590b6a4c9c8f68073096625446af43a98bf6175c1c4850d1c26190c453915522a20ea45108dfd139a313a1d4c50d0bae190c2fd8003139a332c9098c5a80f701ec1d4871e910754dc43a471f8aaa30fa1d4c07b07521c7c2eb85f91382185a38fc71f04f2175c2fc8617114e45447228dfd198d1c7e2fc85552292170e4398bfc8aab175c2fc89bf0c2d01ee0018dbf075207e42eb80030bf6155460e850d0c32190c4548cd7100a106407e81ed1cae0a8474185c305d201ec68a45558752000c2eb850d0c8633b413cc0fd07d64c5493985552346468451882792a190ea62eb80032b8627545158617075222a44c88c208753570c2eb86171152456c4aa896f0bae185c45488051c4200dc4b98883075224a438f820892ab570c519850d22922552519c5d70c2e22a48ad8e2107523be2515d5c30bae36346248cab1c26229c4549155100a484c7418d69229234f24eac0030bae28cc4ea80032b8614342eb8613114e4544454915b144228e43288a2a9473175c30988a922b645241668ef893ab000cae189d5187528de6fe8c0a946b37f46a14a339afe28be5108c7e945728846fe8bce9443102471049658bf236fa01bc4051c41000e0018037175d) (q (ReplayFast.packedGroup 6 0x23e447d82f71016218421283750b52144459b9297167114462f1868b040e030428845a996de03f45124511a2aa043c2888a5716b514465a7894d2aaa25847834117975e045c2888bc9174a2d345cb83f70d0217943678abb1cf64f4417b8b768a23144426f86cf0bc60ff434083711cf62a9c55788fb05ee1a2c2398861155602dc8d989748a23045c2f186cf0a2216a22b2c5b11bfa15945ca45b1978a4f445b945a996962cfc9e883fd1cf60bdc59c45118ca223ec430851117122e5427d8565a7a22d9a288cb9d0ca223ec43085110d9e1a2c05b84fb0aca46cc5ba4565a7a22dba288cb9d0617246c27d8b8527a22d9208bc1170615137e55882e3167d045e08b8b5516c62cdc36783fd0bca39ec345847305ee02dc94391b3169d045e08b84df172e2cf45c486cf0ca21a2c70580b723662d9a26fc4df177d045e08b8b8f09bf2e7423ec5e307c249d41b84117974a2d343f18945022d0c2e5da8b9b176e2d0c5c68b590bce0f9c9679275176626bca6c86c70e320c2c4578b7e861756cc2bf8bb082f3183c20e87850ec502be0bc8e8280ab1844001830b015e015c02a8203089e11f42ec82db116621844878d728987183c20e92b729e6233a23ec5f91a8217642ee88a922b626bc234c96b14350c2e02a827300ae000c227830b059211a42fc8687144e11f4250c37b062511f663985d91c4111a66ab8d77192e12841f085b08617130c2ec844f06160b6c45988611152456c402820300ae243c41e8c168617015c02a844f0986176416d88a722aa22cc43084691152456c40285f9040635046048a1b227a1c640a6830b06ea4c02185c20300aa09cc02b800306160702234c6870e3618744878c72889f080c3a18272861709dc22742038006080c03185f900aa015c18584691a06343c2ec83e109bd11a60318469032e0de423e891b10be22242b2447d80c6176423e8b1105b622ac40095710b2a35b2234cd41160a11a4010430b861609cc3e580030406018c02a827300ae071c38d86bb0f6235541bc87dc8617015c101805504e6000c30880af0bb20b6c45488b3100a21848e4830b07c211a419995750a2225e460444df88d216a2101c05504e6000c31384df0bb209cc02a805704060b6c45488b3100a21848e4830b121e285a101c00300ae015431382731aae30cc694853b02ae201442c890f1aee1ec499b92b7201228fc101462780aa000c0e3827300ae192c35d871b0c4e1a1c51384690d511c6e0cb819518e51aee681894f18c91aa62fc83dd0bb2006a343ca2318f9192e6ab8c971a520f940c983790bfa1b2c6bb86278f62409223ecd771a1e19346ba405588fa015430a82728b674adc2379337036a11fc4f68692876f146457542e183ee1a1c19740558b6611f402a827300ae000c3a88f430db2189c35485d905b6229c45488b3106e456c430890b0c96183c0f6933701d20b841db46a9817e159445988610c9635ca33ec5d9135d192e384864b09f632d2325c37d0cc60fe40108aea8c4f018c69480bf127a36aa23ec62708fa01540fb82730f0a015c001864b192e31f42ec82db1166218427d917d18a9192e313847d04e6015c00189950bb2063c3258e2107f635ca325c5af1aed189e139847d00aa0fc49a645658bb20b6a23ec5d90006015c13980551b4a11f416d88b310c2189c6328c7d09f6159435d8c548c4f0b6c453915500ae56e46b9445982ae0564693405584e61e1402b80030bb216cc6d282db114e22cc8aa88610c96305cadc8bd503f2015427d917d17d101562ec82db1152456c50d8719135e1b1c45391552b722f544598861100a2fec46f866318620fe422c87510c4e3d0c9a782d900aa0e44a15464b8bb2000c02b8da505b6192c2aa88a88c97176400180571b4a0b6c45488051d06349230ac7511e86207c34f830303f2105c3c295f68b674e2c139c05704e636a22d2c5fb08061ce41d585a51ba115964a0837d00422b62288c02115f5130e02b83ae8983146456c43b799c6193465a43af80063692139c5d904e6015c0018da505b6229c454915122b637f41d783b70982015c16d88a722a222a48ad8e4509861c2466843b78006015c6d282db114e45446fe83b71c8a53e466243b787120ebe001805704e6369416d88a722a237f4454915b075e0edc260c4c31a810ede8ad880503f239142618c1706163344181917d07de00fc1db43af8006015c6d282db114e45446fe88a922b620141d78c09103624ac72280b70d8e46d466243af80ae000c1398da500ae0b6c45488a722a207e4722838d075e0fa4377825317d10ebe02b8805262a189a139c5d900ae09cc1d78a2105b622a48ad84c118fa130e1fe87c7135e1bd490244c19442015c16d88a722a20fcc6fe93e718e50ebe02b85fb0006325c20483af1aee0f8425c882919ca4a5c6ab43af8006015c1398c97071257946ab42738bb2015c1d7827314420b6c45388a922a220146fe8a0d0aaa31ca1d7c5d900ae000c6198c970dda0ebc6bb444d8bf6200c402880d22a222a447d94432b0218621d7c94b0dbe0ecc67243ab9bfa065c2b2432992061f3c8c0430b943e305a139cc3714422f52121c8051aa2053447e417982ae3a7a08dc1970e72460205fc46f023603d412185b302f20ef4069847f068a500a040c273250101ee1f781f9082a0e1c18194112ab6) (ReplayFast.packedGroup 6 0xc30a83ef073a130a481c903120a17648a084fb10be222416d8c3a920b240c8a084fb10be22242c58a1d1849240e06e839d0c9516ce2d982c88d271a4c97d48f98bf22eea46ac1b502dd168e1c185a28e4b01ec20f86110e4a034c2ec88d50f6e30fc1f0839f0b1a042c857898d0c9602dcafd820891ab107c30887b729a91c9625c88d511e2000c02a8bb70e4a2f1a478d141187d235625c88d50b0613ec42f88891bbe36fa46acbbf07f20bdc4fd48cf85464bea222c5fb07be199a069d1732882034c06384448e8f176c902458f8abe4252058d2b7034e4cdc52d860f0f0a07e42f98597133a02c42e8853d0c82191c3a3858e831b1ce46e7407b80f6233c26d85f9031a2b8c2ec83e105ee0fe42d3418d8bf2146417d818d07c21f1c90795cf197e0fd41fb86c7195e0e4c3a881ad11260db43de836f077a0f340378498831b0bec0c648cf873e136c1f783b501be233c46a88f1157e1a3445482471d5205ec57748f181be0bdc56488eb848e39ba467c3e10bb2136c2fc85191262186432783f711522f8c402915b227a286c0a687f38e3223f2322c3f7097f176c1ef8930876b0fbc1cf81f9082a0c0c6e593c927a608ea128c68d120107be34688a881bf05cca208eb501be03342da831b044e55ac0f7407b80f62adc20f807b04a214641da8b650f8e2ddc26d86151306483a1dac4db031b0fe428c920e80f717640c683b515c6136c25082db15ca22a4322807a876b176427d885f11120b6c26d418d87c2176402a86110a320bec503818d09b60ad42fc84a10c36483cae7802111520ed43638375100a456c50d8719119e23ac3f985f301ca3f644788cb90b4214bc76084bf265523c62ca855321e91fce5f09337227a03a40ea87f291d701ec1f784c3848e130a467cccf00f632fa0c6c18d09f512862fc83f7094122de1fd89a08eb309a420983910ea21d64983945d0b9e566c16c80f701f6051c358802301260a521acc60303421ce41ac489786920baa449c4170ea20e4c0d4c1a92b4506661fd91f110ae21648aa8221087a087a082c199020922167cd8fab09063e3a0a5c3bd0295220e0048a5c82830504926411b8236225c3cd4875947e4a320c2c007030916de0d881a9046d111618d85b70b6a08a411383c501f21a4c222814a823717fc08d4779a8ee06b423783850ef10da61de8368909754940f0483f882a11bc1128135036a11c2259c09d0a3a04ca154c0fd04d2373498384b3055246a23cbc7971b7a1ce46b047eb8c0656620bbce99054605da183c3cd060e3b323bcc0f5013205dc0f7468381b21a4c3bc81ab0d050e6e1cd87ea907b0fcc43480d9041e0a740b283308fd708d40b387ea9053212c002482387fa2412405c6df05ee43723fcc6b104960a5a16ec29905ba4c423eece5701fa069c0d5823705390c761349179144a0e3c18e47d5882e29423e8c59f283d1f3e2cf852282b70e4c3a88d6701324c1c1349179051a1fe42e780f702b6008a18ec0fb01ee02540114235854208d214ec099026105de0b38177004508d604689ee84630f9c17f81510e3a0c74390883306a60a741184233846608d442647cb966e068459e478b83422e3a3b1d19f0cc9096e4788857106e211412d4179883a4e943a881788d772efc5c7873917751aa62098269072208ec806469baab655ca343d3ff1689192e123918512721a6c33a462787e23ad40b5847f0429179639c8ee08b630ddc59e45a986ee14da2c2c5e52ac908761c8821c8a23475494a94d086170c2c5b744df967e2e7c0b08b7a86171b7c5df425184a22da417d8aaa84a30bdc17c8ab080c32ef43ff806082c71b7c5b7408387ca020a030cbbd00c22eba09ec13d02c5045e1ba953480c3045c4ac8117173a14442f1860707c23be447c88fb1016218427d806109be2d9c5a7830b2aea107442e837504523bdc1f7825089bf4f445a99575250e0fbc12393ff11d6531c59b406191f6218427d88f910160f84a9a837500c22d9c26f891b167216145b28207016e091c0a687d480c34ffc1f088fb10c254d447c880b11de45542d48207029a106c1ba86070f5e518403087a90dc20904a5385b12b660ddc2c88b908b632de47808b828b532cf478087af28c22d22288c511175d12961f984a482f31ebc90b8ef70bda05e22b2c1f707e60cba288c51112b20f8477c88fb10c213ec2b285a9155628245b345a987c23be447d886111f2202c36785e3054212b42d48e7b07ee2abca5a8b3c8b530f8417d8aaf154e55d44ba8e9b0d1515965548a0916a514461f08ef911f6218427d83fb0d022aac2888959155d144647791551e022cac23ec7af28c1045e08b847d17922e945db83e11df223ec43084fb16ee14441fd84ad16c5144634093ff157501ce039829288fb2e742d88b9d022e2ebc1f083fd0bc61b3c77c8e7b11de23ec17b915110c210941ba84df0a2211f41a3856488fb0ff42f183e11df223bc3678e7b05ee23ec430842506ea14449ff8b6108fa2e52288c4df0b52295c9ff8b6089bf4ffc5ba4117977e045c28885b109be2e6a2d8cbaf07fa1a0455b45118a222e8c5cd8b3f0ca223bc8a885b116aa4f44a3d8b6911ea2e822d8d15123ba511c5b4451187c214445da85b116b24f44a3d8b6d176617fc33345b187c2180c333929716d914461f083fd0bc61b3c77c8e7b11de)))) (q (q (ReplayFast.packedGroup 6 0x16ac283888f11f6152c49584490ff920a602a8bb28c770f9c2fe94a5065a185c8dd813c868337c426d415f83820dd40af417d80aa2d7a02dc05b089e01ec64f84f91afd016e227807b02fa016c1a044c18c32384c260405b80b613e617b863a80b7163417b83f90b060ad402d8c9d17ae28540ac8b5a80b717641f782f707f229b40a688290a0e32741f084fb00b6216436385a7111a13e4af94829abba13ea0bec34100f6113c63f82b502fa176445c8d8282fb16343c985fd0b0617641f78b9d1afa268c60c817d14d91cf606e82ba80b3176c20285fd065a529430b805901da0e2c45446c580aa2e822c2c513191105f65ce95e507e2360c0be8d4289f316ac70e437f8a322b6a060c3df0bb60fec2fe8e130a1a229c45488b3291a455440288610c3a3c042c2842500b2066c1bf80a3018220a2227c169196d005604d801482d3113c03d84f90e7a0fa41cf85d902d217ec3628df117d61a3491a46c598ae05a42ec86c509b515d618185748d8b4b3c204884e82d317641f4839f18be17f40b48bf307ce583c67486c5287e0374667868d0802204445482210c3203a428381348d8b17f42ec84db15e6146430c88a70d8a45547808cce82d34d746f88a2909b605a4667484f865a37440c787351bc6331a3afc59f01790ede28683b68e7b1d0c27c45af8a321ada27cc44f00f616bc66983230ebe1cf46f884f90bfa0f842ec8beb0b2e33dc3e385630ef31bec38088988e7b13e42fe83e10bb21cf20b4d2cf03422bcc0b48ce88e7b165c3bc44f989f237c439e8bea8fe7197493a87c70c321c0433e44f9873e136c3f98ea9060613e4454475f8b5e01ec2278cd30646317c2fd839f0ebe37c40af8bca8ebf17ec1f085d912622b3a2d7c44f00f6315c669875f1be216bc1cf886907c217f45f1960f109e3312434c75f1be20fec2fe85d9073e1634a3683e117de583c672884f81ba192a3f9c4db07f61764754873d065a22a40d0915b17c6286c3d1c1730fe51d7e26d83e10bb21d7a3bcc93115dd1d7e1fd928f065a063c0d089952be907be20085fd0bb2185c19694a511520674402838b0146206a0afc3ef03de17720a9c5db07f617f445388a922aa201430e8221227a55940af815300591cf61f783fb0bfa176430b81c113fa22a209ec059027a081a349c5db0baa2fb2234c50d0d6d113e65b807b08d22dbc3a18c57089e0e642ec85fd0c2e1a4c362c8a9114e0e641f4840b06061bbc9e08bf28d2717f42ec8617115257941f4868d17c5113e22785d9237217f41f486172bca22a444684db1dfa288467b873d199d11a65b7807b042a1a4c36284690dda0fec48e8bf288d30fbc23446c598a22f2c62f83230bb617ec3e387470df6158a349c07b042a315c1f784690dda1a4c2d7c9950bb2063c2d744698bfa2f942ec84690dde48d2234c5fd0c2e22a48ad95e5198211a433e46b7834210da349cbcb129e2f8a341c115167118ee2ec863a81a7157c014407b80f6034c65b811d19a5034ead280d284bf097c16f452b83f221a41f9803522ce53cca9988cd0a56083c1ec8f4325c24eba069c0d300f634422fad617052916e692b95f08b67103c3af40df84de041a069c0df01a5126e2898d6e81bf185442e80de858b206c49580b7109d046e2fa87a281bf091c1ce828f0d6e47a42a240d380f6046c06f811d1b0616343bc80d31832176c6a18d7f0e721b7c16885130b3e35ba06fc11b12e2046c03d8d8301be2c4c2ed80f081bf25c460c839f01bd080e4638612823701ec101811b023a2e7413981df1831046e101807b02362e7408d8c19042b450402a411b881e0e6408d875f1689046e1f480550b6616e47858215058a018c24d868313ce2c1c08d8b288d0716946ae85d501e116e62d980c5159116ce47880548937103c1c0919328e908562f9932709360852261cdfd1711080e03d8203023a2e72101c07b040617ec08e84c3134635f2261c5db0c86144c2ca8d6e8407360c08ec40f229501ee08e8cb7023a01ec10184c30b462ff2261c11d0406130c52d85b28b471f64724886902ca16e43414203823a168c1018b808b47168c08e914117f9168e08e85a30b6713ec42f88891bbe34c22d1c11d170204741fc858305ee28540ac8d2e8987047425c8d34837703e4aaf411d898601ec0dd83410b46034c30885b3023a2faa2d9c59701a607e43c2860f266e4adc0d38e350bea4b8435f92d28b470d042d186930b66015459c469384e62dba2d1c34107be01545b68a4f16e50d062c680028377130c03d81df03762fac3bc8341266e4adc42e80f50636024448243418b1a04763bc95cd0216107c30887b7215e26342fc8ddf023a22a48ad86f50cf906ee03d84c30376077c5f541bb898601ec2d186c5037623a449041bb8c1e1cbc4938995103e0e1c3ea88d503761a7c23886e906821b043498344924f249c490cddf19d91b16362892111d323a445446c587be176c20f86110e5e042c4a28303070e2484454880522b6082489e80b7029a50443db83bf0cfa1b1caa886c508ba153c11d82010f05168e261894d0b46160c49488e9900a44f44748b6e929b51ec4a2c921124f22cc430892692532164493cb6f0322331a490ce8919e1244e2868c2e8e4b17ec61f44c380f61c9426192b7266e03d418d809127662174482c39f1207282c8ae44c39206) (q (ReplayFast.packedGroup 6 0xd260be832b16b22d8c5aa8b530a1a0ff40c6417d8006570c0be8bb30d8a2e4c5e38b491266384a19fc31126c600da19ec65117190cee4688b4881030c4401b83d7062200dc9b184db0bf2016c00780810a4a176430c88a7115245548ad838101ee3c041b88b8c81ef0dc45ac40c192ae030459e4081862200dc9b184db0bf2016c00791410bb2020407b833b171216bc558433b8bb217e440b85f9155e0c964f18f00854f0e0459f88d1102102065aa8aa916a6191459b405b862200dc02a805b02020ad43c283ef001e0a9c181917d1d22265440f808112910a9e188803700aa016c0809141054d04063c2841b28960fbc06e81012ba60cba153c00f056a071c26d8311006e4d8c02d87850836512c02a83ef054246cc05b80e311621b8c15381951c72409492d87070ee21dfc3698f3e854f176416d88a9100a0a9cab284a1179d0a9e4688bd082030fbc15080dd01960d0415e85330202008a02dc311006e4d8c30887b725d21844188803726c61edc007805b054e156c0ca8307838e409202dc311006e4d8c00782a70bf2016c3f184a10bb20f8463d89190b4d0a9e188803700aa0a8426d827781ba4612054c1f30c2e229c8aa88a9081248146e88f072aaa1a4435a86890e6e1574428935301521312128c40908022e5a104c5d907ce152a0c1c05500060944414416f84122e8207bc3fb08022e22065c2a701ee132406580b4820303ec183404586061b5c01f8338801f0c4401b800f0676000c20c81f907de0a8492d804501fa09dc35082e909c21a7c06a80c902024764352410185421064174872f1cbe09ac6914045800607e412983ef05421cbc20c833d01fe04040228325056e05bc706833e82df499c0c18a3f008e08a42df8e0e808b040407f80451c1a385a022c3ef05420114a5c816e867b0e7400181f904a61cbc19e433b862200dc1cb800f056a106439781f904a60cec1ce816f87de0a8420c81f9067a03fc08082650d5e05bc01f94e0867b106411284311cbd0cee2f7845f030646fc2ac8a3f23f10cd61fe87468657176c2eb8b42863355bc454426d8efe257a133c5fb12c903363968266801f0c4401b80cd001e10640fc82a107de496c07e86a109c20354129800304ee0ba434f86e50f124f4ca2586610cb1033600780550a4a0e740018311006e106447c80cd0542091c8c291472a0a52ac35985d90c3222a48ad826d11fa275c2ab426d8d8e1c64918426787320b6490b40cd801e0e741888037083207e413382a1048e24e447e826d0aae03340218101067d09b618880370832003c17782e91b9a4cdc18880370006523c36c86110a5201541ce826d0d663d4c2bd426d852e4e3c6fd4267873a09b4396872903d61e241338775052d09b613686ad0529099e3948335065508b62ec87cd246108163a08318801f003c7498311006e10640fc82a107de091c10291a52896496c471950c842b1dd419e41bd81fa1064a9081bd036e08b42388214849b024c486422b85da0ba434a8348801f0e743468a0b0d1a0c4401b8399266e03fc307822b04ce4adc20c85c50e2a0934254800f1a460cf419d827b077e0bac3ce830d05b11c561888037266e0a541738e3487331cb4394876107311a3618880370c224d8c3db467583a224d22e2c39d25ba3ae401e921a8987130c5d2457b95762ae45578ab30baa144c4cb424d849a37ca195c32b149110ae28392150855153619991de8a9316f433a45258a1a146455a44f59d52377c61c4449826e13d40984431879a21221ccc2d91e850e5e07e841903f20a841f786a101ba496c270434185420fbca5c4215854e4bea01bc07b089e015c01b82150e860d0408783970bb20e64435898100b22d321ccc5f916c62cdc4d288f4872f0e242ec83970bb221ac5b143418e860e64292834108160c0c2188803114e3aa4224857b1baa05342ec8d5129122a9a1a0c5250bf20d048aa85d9114e3b6430c4525955203145b1444995722a845e14431a2aa4f049fa8aba87d3229455b4397880a17e430b832d114e06848a888f5172d0d067808993155d085602b844f0682015401b807b089e015c1cc87430bb20b6c45483e9042a21ac77e868d17bd08562ec82db10d622a4653888d2bfa2f7c7ec80e5029a15242a6420997124b3c5d2403780ae113c03d803704122e7201bc037041317644b382da806f08542ec803705b62f4445483e7100a456c10382090f2220ec3c7438196aa3c045c443418bb200da128cb8d259e2eda02dcc6f0b4a321202bc44f00f6016c1c08c9f00ae0fa48cc839708220d042fe82510862384c33b88a90d1a3122218c5d90bfa112438a8db284a30d042ec84db072e466420883c50bfa0fa406e801526be1b1c1288e050b8a240428994471b3d094662488191851015e64f85fd04a2133c02b850d0cee1b3c5e385c5082210c45a4425187d220a4292874318760e646df82511c8914968dc8062870316341c0444990d630da1c0c05b0892149422780032372043c0d983808a97113410343818bb217f430b88a7115245441c0854b2bca16aa1c0c3e908160c0c1c093c11c0a30fa2d5ce45177d152e51680591815149602d844f00f606cc2ec84052912529429289e7129511262c6805b089e01ec15a81b3000646e42ec886b00062d8c5ef84490b06329a224ce0102b2268c2808807101a) (ReplayFast.packedGroup 6 0x4cc0748221102245544028857227a109c17b8262833306641b8844e833317f417b851314be0662018c3fb07be17f42ed81f100610b4e3af82d286e356cc67542d38bfa06fc2ed8611291a186407488a9100a559405b844284c7113c0b08cea827b0fec2ed83490279052e0df85db05860734087813d037e17f42ed8936806352345208619114e22a48aa88050c3a559489e80a3005e52b43ef86910061024604887dd037e165c64e95b302950706b078c9482970e6c63340918296024463f81bf038217e402b85970a82319a0e0c1bf18ae07042cf858483830f7c2ed864e81231cb499b92b714b64ecc07a80f9034e0c6c11b80910b2e35f4ad981be8123024409c85070e5a06fc2ed859703820fe41a486190bf256cc6db41c18bb607044548349100a0fdcabc8cc8838318642fc8cec8297052c63f814b02fa06fc1ef839682970b4c06e8611002a163413387b70296334c6c181bf0bb611046b7414b84ce1cb408581bf0bb6098cae68371215e26340a5837703810dc6ae681bf04ce0f8c2ed8ced06e2333c1bb801a86e30e6466342d3837e0b4c188872d18fe0f7c25c42d3837e0dc416983e318fe12e60be839798ae199c65142d385a6113a1b8c59f0b1a184429180bd04ce0e5c0df85db23b6454466983711b05111604c8138872f1cb40df82632b9a042c84d85db04ce263412a81c106ee165c0a58cc884c751ec133826286e70fe41a44263837e0e4c2ed81ad0c2e22a4402826322790d66649850919110d261f188a91e4a22ca169c72d18c2111463640f3863603ca166c2f7033107be4fc81ef19fd083e2fd85db191d05c60b88704837f06fc308820f013246e406c87d0846b474cac7420f85a608d418881bf07d6466c720820f059a17f41f293a9187d0b365ef82cd14050b4e11a8311037e57841f583a523363904107834905a6304c60486df01ba17641f2935f0d8e2262169c1bf046a0c441d283eb2336390410783490bb20f941ac86df05a62264363935f01ba163461943599c8230fa169c6df05fe07cc937835905a650d21a4c5d917aa2f7c16680dd1c8a4d7c6f38900841f083c5f5423597fa06fc1f583a5085a0f149e780991cbe1dbc758420f9c7a06fe11a85a31be2450410781bf0bfa34444398d72837f318463e81bf10e5083e11a80d91c92174c8a091cd107a37c410783490c220dcc286948d01d2110a1b9c3fb19c20bdc1cb8da2869317f418ac7a51a49083e11a80d907e6083c0a69141239a20f46f885a3062a1f2c1b991cd0f990c56227837318c908d611a8c18858f17641fd85fd03e60f74a4696050c320b1c45488b31066456c43094d9062a526211ac2350692176425c44c990e62fa225cc4b907ba2fac17b928e897317f425c8913291a186407488b310c2246c5128873181112e61fd85fd01ba12e4283833f0136278c4f044b98bfa523430c80e9115222cc8ad8861123628942cb85588693176411a83dd0fd612e45eb8a5b27660d2426489130c9e583c5f444c98b2e132225cc4b917d51fae3ee8bd6887f456c2234235846a2ff20a9c3e10bb217f43e38153087e573a11ac7eb046a13e422744b9897230fa11ac7f30f0a106ca2582348fe70f5c2ec85fd187e302c1f087f28fd71cb45eb47cd98b20f0c2c68c5a8f9732541e1858d192d1e7636783772811110e0988443026913268a0872d0fba2fac17b84c918711de645488b322b621843308558810319bc04046c580061b12170c3f305c105e62ce8178875717fc1d542c98b460b22322c3910c8919861ee86608d5318e435445258a4a01823b0ced500c10d0606a83408657015419547478bfa1faa3a1c5d900c11d062278cbc80b7073402d4037862200da02bc31100ad1cde06888ce82d30c440b44273839a09ca02ac1cd00a90d561ff83548ac70b9c4e344ef8bb6158a255c4ab09dd1cb63ee807a8e53160c031471587c617540b083198bfa0c6430b46cb8bf217f464046a58812529232bc5fb0cad1a3632c8adc8cc30fdcaed41538bb2054a32cc8651d51195e1fe801a8c8b106c3a8845a8c1b3164726844e8b8b195c62b45a79b1256cc68c457b889e55e466a455d98da391422745599c9a30322abc6d90fa900b620482330059135e36c873509ad152ead98d1083cb0ddc0f24541ab663272269c80509a621da270d5791af90e061c98d67082606a401142cb87020b2c7a14381859615020b2c51915f9052e2fc8d6308823532070c3dd070102c606d80b1006b038401a81a710f20c6a01ac4190cb208a40b280350b7e052a268c58d00c513268ba8c0a8953300c6fe8bf484c7053413143999bfa450c48d43978e4652ba1c0c37710450dc63068664869317e461d433f8a26309219ec17307e207dc102c3030826081476141538ef21f1a09ec3fb07ce17f40f9861728de0cb445488050d22054c09e433b8bf60ff425f402daaaa00b478342a780422b0a0f2c1a10d9505f62fe84d082df003c72b81ab034e03f414e8471280a18443e740cd8e520332060c1e5256d020613e822a801f0c4401b83d7067e0c4401b808100b60fbc150800f0182040400185d91daa23e430c88a7115245544f8915b0bb2000c19d82a701ee1874780833d0f95030619f8311006e020402d82a1001e0304188803701020a8413b40c193e2000c195817d0692060c0b784690181))) (q (ReplayFast.packedGroup 6 0x2cdc1d8c32115510cce2fc83dd03ca2cf408a8aae8643176428c82fb10721862043c321010e1a0a190caa712220b3455542c78cb2165c56e42558c221532101d1c90406060c26d4203a392110c2cb8b9c83831cdc0558456824b160c5dd40cf84c6033a07bc37d0041033e26d85f901ee10e410183dd0bb2070406782551db2186445488b322b621843c888670d8e04945b7425589b607042ec85f907ba149430c88b310c2219c12a891b10e61c245c641c18bb217e41ee805506fa0b6c7ec80e5062622a40a683b11082456c1908791047e37da067c5d90382136c2fc82b501ee10e410183dd10e62ad476c864f019e2aaa0e0c0f70872136c2fc8659228201544398bb081ef070410182b52282018c02a85f90666176430c88a922b60b1c2cb80f6858f0ccc2ec86191166218448d83dd07f60b1ca4680e9126221cc5828a2515d5070615a81c100c510c61fc8930838345042fc820307ba176432c81c107f60f7449888731645080e13184490b06080c8e484391afa24f45ce40cf883a183c7ec85651c1a05b4132863d019e10c2224d1c90406018c2fc8439085a112418886111fb203940b68b130a320f94ae786c70b9a0b4a224c06308874724220c6591af910e620e860f06221e14445852a8407080c2c191c90d9610e48a0842c8873165c101442d80aa21cc5cd4203a282080a1ffc6591629080e8e483110bb20ad436582031152456c1e1c87312150cfe61d8581067d06c60108abc83530e3c0d48713036251aa1d7c89d16290aae10b817f05550e5e8628269002d08c61ff8230870346e40484373a83a11aa195c9cf06550dc6a3d806286b3201443b432b8bf2145430942d38b2a43d2162c3a320290ab603381c4844b11d49f086410e6501c623b93bb00e2089212bc57b17c908f60388130833b0df41fc831282df20146a8814d11a20ef478880dd2aa211742a786e71476482205ec08f017a01ec0b78b80817b024404780a7033a178405e8a18833b029c1308257033a283c0478bb8833b02442f7819d014e107430787850ab6023c5ce823d2a46029a11ec917098e1ec48db419d814e0984047819d141e2d120cec08f04ae2ee42ec85f9011e2dbc11e85130339029e0538263a28202420cec595174d029e0ce8263014e060a131c19d04ae07c41f285d90122023c5ce8bbf16de16ac480915b0f221b1c1f5943f01ba0af45c7829924dd095e0478b44833b17e40478b45177e067427781ef8df61f1a0dfc0fd107d060e0478b9c8137023c5b7409181224724001c08f0136023c00780550e86024400185fd030610340df8b7f170e11a47098b79114e0e3440a41bf800617f402a808f0d1e02440c189cd0122000c02a808f04c60ecc5a14183811e003c02a818316fe2e1c33b844e8307000c2fe8055011e1a3c0478055000617f412a8091037e07bc12b83890305095e0478055000617f433b8254837f000c04780550e86043c33b89690dbe511ca4e8901033e10e43524091811e01545ce808f001e000c2fe805501221e945bf4091811e015412b8003037e17f41ee809103ca0ab43ac8b8c855b000c131c5fd10e5095e00185fd00aa023c12b8743001e113c5bf83e104c5095e0478055000617f412a85fd07ba01543a187610c9d06fe0df808f00aa2efa0dfc08f00aa2e740a98003811e01545ad95a50005024643983ae8007023c02a8b5b00060244099c1ed0b6a3922048c003282e04ca001c08f00aa2d6c047800f0006015404881bf16f62cec5bf8b8307be293a0dfc08f00aa0b1407e8419011e000c02a82a105d209640df87bd11f2063c1568873144a2e320dfc08f0d421b640df409180aa023c048808f00aa095c162cb9b0e3e1b12131c50d0c9d095e1ee808f0656000c02a88f90ec2083c02a823d04ab21cc5b6423d86e61862107c64f167107be5a18b390cee2d320dfc055168a06763888bbe8333023c5ad41718c1e1f52099c08f00aa000c5dd808f00aa024404780550fb202f60a683c31771029e13082788137000c02a8bba812300dc03d8b50811f02640df809100620fac1d2842d078e023c06e82bd07ea176c224813901d226c2048c03107d60e9421683c7011e037415e86c707ea3904a27919b037e24ac47791510b8a26a4651408f8b3e023c01883eb233639040be83a5085a0fd4308944f2bc206fc2ed8523017a18643828171115203a4269844e811f00c472083eb289e042c8cd85c50b3e18441ac8523213500c62cb8199006206fc048808f01ba029c04d851d026603a40ce81010a9635f20cecd830bfa232c78340a78332023c0658597006202442fe81bf0bb6043c24d8619115220148ad820f02024efc468916927060ef41588719058a3c4411e80a704aa07ba053c5fd0bb61864454915b22d220146a883e7114e07c45258d131a8a0c5c2008437033a213438280a7071508f61c9875107021c5c12b823c841f17f42ed86191152083ca4a85a6841f0a842fe85db0c32083c47b88a8811f02442fe81bf0bb600c40478619115220142cb81991afa55e41cd8d108333165c01880910bfa06fc2ed810f0c2e0f9c0f888a7115220142bd8405046601620a5c5831afd00c604883fb0bfa06fc2ed82d301ba00c40a5850713c60fec2fe822101d21952018c1bf01220b4c26780310a0e03741fd83df0bfa043c2cb81990136) (q (ReplayFast.packedGroup 6 0xe0407fc0211b0503c626d85f9157a2b747548659134a22a45688dfd07de1bbc56940c596ba19645a8405b8042015a02cc5fd2469015e8a082728063136c02d805900ae1464018802101fe04f4062844f169e28444dc8bcb0c36313c45488b322b621844078c5107da102c2ec83e50f221b1c0728fd902da3c7c15d87d7079a0a9412580f0827b165c02d40ff80620232078c26f0476566a02dc4db00ae00c402d8169018a02360108ca280b7015c018805b0bb203c4227865918b1016e0108ca70cb231b202cc05b00420ad4ae1805500ae00c402c8c9b18be2d8c70988b310c20b8c27d8bdf0426321202cc0c500aa113c5a78c550bae18a402c8bcb0426314202dc021056a570c02b80311186130445388a922a2456c02d816901e2328a02dc0210aba016c332860c80b700844398c9a80b3008419180ae80af136c01095c100622b3c5708665120e22247548add0bb2190c289859515ad00c604681690cf205a402b805900624b3c33b805b1dfa575c435405b801e0fbc2ba8b048063003c02c853f02d2101402d83110bfa008449f85d900623bf431d8acc80630084593960f07ce0f845668213006101660b4866b02d2008449f8b3301fe01648a08acc81ff008402b85d502d2101419681a1161a24fc00785fd164e1e9402c803114522b32046c4db01be146409e80ff089e023426785fd0bb20f94b0080a98d9a02a20a5c80507c6575434887c8827b03fc08dc02119e103fe33c80de81db008461f40df95da19ac067c021165d02362fe82b5011a19e422783b70bb20f9403186191152456c3c787910e42033c43980a8819f113c010887319d102be1ee8930811b17f4046844f10e62baa046c5fd019a176415a8b2b0042023405780cf15f627ac49786590cca527459189010d4a067c10980ed07162b1a067c5fd0cee03360108b2710e62c02057c5d90bfa00c41f0866700422c041b083dd0c9d023602a8021157619dc55a403180422c64588867715cd00860578021001e03340578021001e472401882b505420fbc3c2841b28961844123808d122a4614a8680cf02f64984aab86c709da0ba43d080010ac6046c8bd40cfa39200840078031015e0a841f7841b011a4614aab926104aa158c17440cd873e03341b940878542106c07e82e90f7a1a8c1b183670e4e0b2c36980de8043008404880af010e06742ec80cf01ba03fc07e8bfd027a144c2598d1c827b021c20d809101fa049415082e904d204f42fc8d051a620dec0de82490e1504f607e82a108360ba4048808707c2049413485010d421864ae788a911661b1c8ad886114363a8c38c816f1a0d03fe010808f010e06740678b8118ce1bb45fe4021810e06742ec80cf015e136c2fc814b02ca186445488ad100a1fbc09e81b1256e4cdc07480ff07c2573c25086c7041e00843d681d5040e080c5fa420f95ea080ead583448363021c5c080cf010e06742ec84db015e059409e814b03620bec90783f710de34120d8c3e109b617e4ae786c71e221864454915b14361c6430780871582388cad593bf049609040f5830d0c7a099439b831a827b04f40438c66827b136c2fc8087033a176406780af05860fec71083e112622b0409e81650c31052e0a584da833b098c26d91410297033c2fc80870629033e04391c91a2102be04380af011e00dc03d80cf18cd04960478b80815f021c22780af00f6033c26d85f907f20bdc2ec83e106fe4832067c087089e13e4057c087239202bc04780371a2102be8e4808700f631fc043844f239219e45894087815e033c04385db028614ec40688fb12561c044bc40cf810e02bc50891c902962762057c0cf036202bc2c18c3a815f04940ce81b105960ccc04385d9015e03f402a80cf05b61284454915b0cfa1b1c06f8c0a8363021c49e80cf187106760678087127a30e42c18c3b0666021c06785f9033a2faa092c125019e2f5a092c0cf06660f74043837d0bb224f461c85fd1282526442f8889067e186206fc7370f7a03741a2845f2aa2012415d40af810e04941be80df256e063c0d885db015d06c626d80cf0c22021c06f9337036203fc02a92b7031e04941be820305961284153875102e20d149a786e308be038c36982d284070df40e6831109ea22ac459880110c2076c21482fb004906c6067808701be183c20e812500aa25f49da84db00aa18442fc81b1077210ac363861b1152456c33e41b187ba176449e843081bf021c06f8087024a033c26d837d128206c2092c0870666037e50884da810f037c0438203017a083cad981251771080e101820f0762136c2fc83208763037c55b420f841e037e04380df076110e61fb834881bf037c8e4803109b617e432c83210b2e2ca206fc0df10de472401884db0bb217e40678ac905f6146430c85970ef1037e8e4803109b619642ec83dd0bf2033c30884311592146449895cf0c9e0fdc36384c917c607043a881ad266e0e4c06f836e88632b2c2188bec876347242cb80310882136a199d1c9019e3062163c8c115b5021e043808f16b6021c10185fd058e247c2ee42c7811e083e0678b44810f136c10180cf0bf20b1c76c808708721764199948d01d22892043c5d907ba021c1d8820e858f17e422182c706421964067859717b1110e2fc85d907ba0fec4988443019e2b22221c91f1bbd021e2fe80868873) (ReplayFast.packedGroup 6 0x2dc1e8957f0d8e07848da8d44808b00cc2ec80c50bf6185c454915b114e454400185591bfa136a001c0330bb200c406285fb0c2e22a4459880510c2000c1f1853b10ee575405b804507a255fc36381e1236a137a022c5d9018a00c4022807b0bb203142fd861711522014270800389b600cc2ec80c5019e026c0c485fb0c2e22a48ad88a722aa000c0188e79168e306c68483e507a21e3c5ec86c70e320e344e280d183f2104c15083eb236a0f6407180d1061209944e18022819f176401880cf00f70ff403d40cf806600c473c89ab18350316019802110da031408d80df019e17e419085a68237031402a84da819f031401880df019b0fac3f38dde818b00cc0108c45127a196406f8b4c815f0df42d8409b87fa0f740188e550cae023626b920480f71b6c902405b8066306200dc0330042304c1fb8725003501560108a11141e2f0a001c03300620ad4aa480630bf2185c45388a922a2456c0018dfd00aa0ff490286d9218a0d242ac4055806200ccaa482b500c617e430b88a9100a000c02a88a722a237f48ad805b008a0fac468855880ab0ad40318055006619645a38ab90c522ec202dc2b500c6000c01983af0cb2033a001c0330cb2000a022c9ab006100fe010893d194d00ce02d8032806f104c10e4033808a00fc019800f006e043c26d851900f62de42ec8403031901ee01b810f09b600fc0198519228217ec3a18619114e45446fe8873171901168a0803f006600dc08780310e86149402286db0a6901160198037021e14943a1803f001e00c40228b7b071a37642d98b50808b00c415080330e8600fc2fd8037021e149430c88a7082610b41c695910b6621cc5ac403f82da00ce01b803300f6450402280311116037c01f85d907fa17e428c8dcf0c321ce4454843f18e500fe04d804507fa00c444585d905420fcc01f8c650a1e023201fc1f7007d026e02283fd0305023636d88e4808b4504022403f82e60e149a8803f0dad0116018888b011a037c2fc82a107e607dc01085191c7a186463e88a7115221cc367915122b6318491895c9070a1c64022408d8bae230c1098c7c80f7008401980311116328a019d141006e176403d815301be01ec96784090bf200c40108611006614649018dd90e0a239439a8d4101d21b643db88730d9e33fc116839f0e323a543c1946704fa0bca019c07b01be10242fc80311452146430c8dcf114e1cd48aa9555031e00cc688803100f61024514851901be17e430c88a71b9e4554aaa8735031e00cc02c915b0b2e0f0a03dc07b01be17e404685af00421e946ad408d80f60fec01883f303ee0084046809b02e6081204dc6811a5902361fd80df0bf202ba03dc02100f628a46c1407b81be00c471e80211af6352c28786b6806f00c401b808f00f602345ad8347177501ee03d8037012217cc047800f070200c405e808d16a22d541cc80c505562d4a046c07b02a605a401b407b82de00de55b81f70062037c4458e3d006e01ec04683fd01362b448a082530bb22b4c39c82c71b9d026e06f807b006207dc4458e3d006e054c046caf715aa094c9678b0280f700c471e803701be222c0fb802116022b848a082530bb22c340d08301086d00de018888b00f600dc2cb80df0d1a037c1cc80310cb24a5c584407b81be165c1ff40378622037c2fc80210cb22ccc0e180cc8063046c2fd8037006201ec046813d00b600de01b809b16de037e04784da8137037c01b809b16dd04f601b8bea81bf060401880bd006e046c06f8b3915560cec5b440df806202f408d807b02f604f406f417b8236060401880bd006e05ec5734181806e06048e68b6e830300dc0c08cea823700dc08d41818062196403d413d8bb204f20bdc597006e1a4c2fd803100f6146430c88a9100a095c09ec5fb07fa02ba082c8a911662014430853b12a624f460d40378bb221ac01b40cf9aea18a460d4057835a4c7201bc03100f6008401b893d019e043c02b810500c604f4076853b0b022014454817a80af008402b803682f73adc6cd40cf806201ec01b893d004236ec067858302f5033e018807b006e033c082c021142230fa067c021006e09cc06791b9165d033e0cc85d9004200dc139803100f603fc0c0885f11120b6c06781051b7d0666018807b006e24f409ec0211b7500de0b6803112e200c403d803701fe04f41fc818387ca023c26d85f9079504f604783110042165c436409b92e200c2001c02100060ad403185f90bb236bc43685c3188900de01b91cd02d900de8a0803100f6008400182b500c617e432c88731b5d00c60108031011e026c01b844f18be2d3c2fd8183179602362ed94730a7500de04d8031011e00dc6338183027a0234203809b004217144d4890114ee2f5a0c1c09b0062023c01b8c6700620e0409e808d0bf6026c01083e518fe0df42e28fe8827b00c404d8198811b023404dc0310306113c2ec83e5013606740c18beb0062060c09e838102a6334a0c1c66b027b1764018808f006e04f41f3816f030606760ab8318827b008409e8c3e8307008469a41698702060a09ec0310702023c01b802102d204f407f816f1a6a0084407885f111205ec2c08a1d1b3505ee0108dbe827b00c40478037004204f40b78d350bfa0084407885f111238dc6dd416f811e05b60108bbe82d3008409e8d35011e00844a08bbe827b))))) (q (q (q (ReplayFast.packedGroup 6 0x107c04785670061023e05893b3256e4cdc0c780e9011e0bd402c91750cc2215c42288630e6a3d0c36c8435000647346d6408f80060fe41f28b2516160bdc03dc5e30f39016e001803700b601ec2b383ed233501ee0018b17166a23d4109890110422cc202dc003134e360202cc0031ac101160018ca0806f165c01b80450b3a000c20f83e5194a317456f82f50ace45d463c80030ea2105c8a081a9193212ec9f685b50aad01162cb83e5006e011402a83fb05f6109c42c915b1c9a33aa02ac6011d790116001859d165900fe00180eb19dd00de2ce8003006e320c62e8213134e32946568e4d0bfe1d8a01bc003006e336410989a719ea33f472688ef22a237f41c48ccc806f000c01b82131b0100de001803701d618041f28021134e450401f8e4d11de455439883891ad64ea46ac403f800637149d48dac806f000c1f28b1715e22b7c1098601134e2cc459a87230bbe4f6c3324033800633ba018c003165900b60018dc08043000c6c0401b8eae116a007c76700ad000e001800f01be17e4010801b07fa17641f089310006003c06f802100360ff42fc815f0006003c00d80210bb2023c01683b501be00cc56187391ca9006e0108003001e037c2ec8037007e006c001800f0062188401683b51a8500fe001800f0062023c01683b501be17e43108b03134a37f201bc5d90042000c0078031011e00b41da80df0c4200cc602801b15890086001800f006200dc02280210bb2037c2fc83ef0fc10086001800f011e00b41da80df0bf2008458683f702bd00de001800f0062188407f402d805a000c0078033011e00dc02a803f0b2e0cec078403f806e000c00780310c42023c01f85d9005a037c56a801b18dd015605e80378006003c01886210066023c01f85d9005a037c2fc92cf00b2456c0a98037180a22441f380a9125500fe01880030542003c31083ef004218443db8e911d261b5a016c0450006003c01886210c22023c06f85f900421edc7488e9322fa00b45708c850fc612fa016c003001e00c43108611011e00843db8e911d2645f402285d901be17e401687e3022a0c94586402d8006003c06f808f006218840108b190b5e352a001c021006201ec0018279007e17ec02a809b00b5000e0018c67012200fc02a85fb07ce176c0f8807b021e00c41618209089a05540a7881b005a229c30b409b89de07bc19a40918006049403d408d925a034203dc07b011a01ec01f800302ca024419d8d10812301ec01f85fb000613bc57b407b8bb200fc2fd8003006600c40108ac10a32136c30c88a722a212a446b8bf707d637645e681f926aa2cec139809b1c861b6444a82d080b7000c68840558066000c5fe403f8042000c69a403796064b3c56a401b88061ce428c8dce8007000c01b803f00360f8c02a85fb0bb6185c45488052af214ec047802100f655fc05384e3173e160c5d0401b807e000c048803100b61764001808f003600fc06685fb080602bc1bc85a5019e00cc30b85830209033e0198313183902be01980af167d03362fd8033180a0ff4057c0af062500fe0018031004201142ed803f0a76201445486170bee07b40be403f800600dc047803100422d8c0538347178d00de00d8003006e176408780cd007e043c06684090bfa023c0198031167a176430b9205294a0f94453865d0db203a41a68b3f05324f52066c5fd03e600c416185db07c60c6430b815d02a2229c454802d06b100fe01995e5181500de00d8003011e00cc01080370bb60f8c38a831902ae00fc5e1403780422d344a78c128037000c00d85fb006e176c1f18617019a015604880550061033601882c3021e07c42ed83e3114e22a440288772baa05740a8802d0a76023c010807b014e26f43cf8ba080f71e7c5aa402da2aa00b201bc01b000600dc048803100b70f9402ac3d10d8e03748da4037800600c4019807b006e26f461d403780aa006c019805b12a6215c5eb91510ee61cd401885fb22aa00da03dc00300620084154807b017b00cc5eb407b80aa00cc4a08c1880ab000c04780ce8037000c0188021008a176c1f1801b00f6023c010803f807e160c5e3403f8bb6023c01880211bbe02f44548b63100a456c48f887712562e9405b8672803701141f185db00060244047803100aa006c0ab89790632141c0df803e80f714ec0ab8805063222a430b807b137a328a03dc02104cd006e047802117862f1c38a89bd16c5000e001807b0b2e006c066808d0bf6176c30b88a9100a14ec4539151004255fc27184c309b5033600180cd0e51033e0198b44819b01ec00d85d90bf6185c4539151006628da00dc00300f6006c0468597006600845a68c13159a0de426d85d9004200cc0cb832b0b2a30b200dc00300f6165c00d8729004228446ef8b9708722e9200dc03307ca00845a68c2106fa176400d408d8062033426d407b811a01ea062c2010be9026e1f5835b262902361c69315006101ee018807b019e026c2ed80c507fa138c0468e54818b176c2fd86171152201429d8b9c813701ec02d85d9013501ee00180c5019e01ec26d80210bf228441908ba480f7008455d8b1900f628441b840cf8b2e000a062c03300422b34610859701ee2d3203dc02115761bb45704045806603b2001c0310bb2000c06285fb0c2e229c45488b322a22014430804507c6136c43b95791bfa) (ReplayFast.packedGroup 6 0xdec77643138ce20ce20eac5471ec607547f8430d9c3637240e78e38860302bc01842f585fe055ca89419983320244ad981a085e701640928379011d03be2db80ee85b70fc453640d5849e14c2027c3ef07b21abc02780d505690b4e0aa813d261a13720d8c19d04ba06c498686cf000612ba168c3e70ca21a9c34588ef005e4554119821f12c20882165c88713161bec3819132858f1b3c0a742b5877a53aa158c0dd09fe4e0c39e400380064562157c0031bfd0a9e00195a880c3000c030429b8006159a148c0030c610a16001876884f3000c9f94273800625ea137c0032b39099e00189f284cb000c94142638006499212fc00316c109760018c5c84af000c5ba42558006369a129c0031b85092e0018ccc845b000c60842258006342a111c0031ab108760018d488427000c6b5420f800636b2104c003194908160018bc08407000c6c341ef800633d20f2c0031b89070e0018dbc837f000c6c541bd80062f720d8c003193106a60018c788343000c635419d8006320a0ccc00315bd06360018ba28307000c6bc41818006284a0bec0031a5505ee0018b8482ef000c69c4173800634ea0b7c0031a2d05b60018d3e82d3000c5e2416780062e520b2c0031695057e0018c1e82b7000c6154155800630d20a9c0031801053e0018ce6827b000c5f8412980063362092c0031779046e0018d8e822b000c6564111800636d2055c00319f9027e0018da080cb000c534403b8006337a00dc38f001a0e5ca1591a4802f0e74758400da18a02ac00b8105077a2894134839113ea1acc03282950076027c006801a802f02ac8628017020a0ef408d40178156431408283bd002e26b432291d8802f02ac8628105077a09a400b831d071e17d4942401781560aec8f390c5022a04941508a25025204e40018a25054243140559185020a0fac1f98115024a0aec12591e7025203f403093a3077a09a41428017250a0444946813d029e054c2c8800319324a5c6da415388b230dc60b8bfb1dd230c20a7cffd1ffe121c7fd413d9846364c6b68e611a3504a620981292a0a0282094d3a3105e04447b58b1a824b43140558249057609a49758669072200ea08aca25218a149c09680ab020a0ef41348115023709a4209876b2b3504561c88294803709a49428413003647ba055c0ab0e120e4406c8a2524c201b4032876b08a902ae5128269022a0abc49180ab0252569a08ad0c5144a09a41508413022a03ec258823706120cbc1ec91a125d624b208ac0ab1d8e56f493395a70932092414892ea820b0a849f8918e81ff1d6c8ff40f78f0e1e240f540f18f5e03c4079c41b274903c61b2945881df091c1f7918502ee4d42076c3bb11b103ae035847a81bf043c1f5897107424714af093cf1c7a0f141e380eb048e561c1ea8337228e037c0b3876f2a524fbc41289ac81d703448e284111c7a042c0018cef00060be483486df0b2e18c2071c3a10ef6019206fd185219a1dbc03240d1821e00da058c5ed1d690256010808980060254058859d021e02240688a13180234ec6358d0b0c0214dc1668f0106ea1d0440880991c461fe48ad88d1277e19448b482b12802092469587191e22032c0f58241061a008a068c0890b3a0254068800307c2311c5ee8c110c020792068c003012a167404480d106ee56cc2cb8d6481a3000c9418003021e46bc65080cd8bce0f8491995c50da211cc42b88590e3a1c8436486cf106e08cc4028d5102a2057418b884d014a030c3ef87b90f761f1407782f70dba097a044c0030b3a34cc058815b000602c404a859d187a000c8ac84170ea20e4c1a183e1235e1e4c08785e7019a0bdc27d8e7b295e215c42c86c70d921b3c366871d04662014abf881b1aa2430c05b815102ba0c5c426829905360af406183bd0fbe0dac04487b90f8a470c317846d2181033600195b32b59025605892b704c24cdc07a80f3276621741d380948163000c2ce87b701a202c406f80cd1a7d037e00193f301be242402287470f2e000c6e385a91ad5037e0018c4718962f742f28c108163000c69987b7063a000c9f995a90216437417b8bf119fa02c462e40d18fba000cad494d2819f000c61e40cd800634ec63592cf1a1502f667093d1192502c64849442815f000c12e40a780063c64699409b8006366201bc4d1006b00dc01a809b07e2513a04dc003006a0e7c01b945502e607dca53809b288245cca7885bb0ace0a8420d8707289622c204dc003006a05cc7ec8037067a515458b8b2516160f842f180a7166a1e8c04d40a7800600d4a2a803711162b7c58b83fb067a2c2c0d0860102e63f6459280a7044603a41cf94a703ee106c38391ce814f10fc40840358b3a00d203dd5b7121500d60018d33006e1fdc05780210162000c01b807b006a4a0c05382fb18f20ddc3f88a5280f700dc445800307ca4a0c05e8c7919320bec03d40bd80060f9430081e50d023562058c0af0042000c585837705fe02c48a08b248163000c1fb8037088e23bc8aa9151108a37f4150888b166a2b7c20d81a10e6256241a940af80060e4c01b80310ace224c3a88d6707e61c4c1508533072d02a623a86970449029e00183dd0c0207946b040378b3a00da04dd4ef0f1d00de0018037011e0c9c018409180060c9a047c0031a6500de2ce8003006e33ba02dc0031b7100de001803700b6)) (q (ReplayFast.packedGroup 6 0x9de048803082bf057c0b783df02a5057e1ee83e302bd09be14182ec807f00fc02242638122023a059c0b307b10986157808e843710040f9884d0532086a0f1c27725d506ee20d82d9112d050e3568249052503561f881f706064d043ae89bb26221a7c36089e501aa0ce207ed523019e03f40488021011e0bec0a140fd81fa00c20a1c021053621bc2f38143024901c60488070836f078c2468487205506ae0ca819718e906460d5871b1aad05d686986f321a902fe05f88c50de61bdc89a415582aa05d48938481220505d6243848321f5055688890f1091a4462089c2fb0fa5032e1bd837d04490216ad98165113e08b203cc741027a55e40f7407182de057cad9820280bb0bdc1638154802b56940898075002a07e43c2841d00ba01c495b82c907e6036406581b702ea256c187807880e3005404280610b3e01c2042c015261a0a74089805d04c602143638e7b02ab0bdc099813c810b044c00a829d010a4c3402e885d04c6188c05b819102aa0bdcae2813c83230dd42a2949a82ab4c341f084232812216436788052aca055202ec29d002a044c9d9806100ba064430a8084832306ec95b87d907e603640da87d6810b4c340428133058e1b3c17b827e8197032c3ec408587c24c3409e815502a60bdc1fc86cf06fa502202ec01502e226b408992c2802b56940109141019e037400a8113024a02140c882612b4a0172130c5e704c63bac04741918226037400a812510e204ce2f383e10f221a9c09988fb029a218427d8191049608e61c18752810b037404241338bce0f843c886a711f6055c43084fb0e81021628e8084802b0054038411384c20a7420c80fd0d421f7409982a12342468c4a18a31144a033c2f3805904de08e405b80dd0226018211cc23905750a76ad2802084ff050c0be427b8dbe511ca4e93e3087a24020c1c60305a105660af818304061b3c0ac86a684ab000c1f0842110b2456c223825484b7129c98c4257877652f207cc0f9128e236c4ff41eda03e07b47bb422b9c9e0c320f6c1cf2001079e30193a883c740d48198481205d06ae38d8193192d069e1fd811d87c24d2a07cc94701f2123c2408f9681f33e2c24490ea81b70a9ca1340bfa27244dc37e912e816b0a8c06480b5099614b2043c18d05ee095a02ec05d00e2049430a808f010e033c05f947b00b619340e140878042179c0ab81432b661a9c17b805b0d9e00cc043825481af0d14ad180228197012421d40c186f205b202ed5a500ba01d615380da80bb1edc03a8071003e0b0c20c80fd0d4246848d1813305420ba476692a70182017429180e1225a032c367815481971edc29180e1225a03e4367818280bb007c10c810f099e037439e827b04fa032c7f6911b1f9a3ebc02e80a3004e035c06140f98a460184070912d0d9e05f4730811081834a9c00f80c10e7a148c07090d0818309ec13e80c080eb01d436c86a1054d01d608e807501b7042c0f340758f6e007c03a80fd05da4a9c88f841905de395c1a380db026e04c47d9852309e6121488340db84f609a413f854881af4d143ef40cb8dfe447437f848b1f6103067bf90c90916435a03ac07100ea1edc1a38e57234616841ce872f0552533c2de95430f0501d672b81ed00ea16fc1a391a3234203f420c87b700e2007c09b81310a4613cc06580d70c660d142d0822b0e5e09ac0f18dd680e3167406080710216395c0d581a701f101c603895150132096a038c0990b3a0304038825b021603f426c8137012a036c291425b8182167412d82a7083203f472b947d026e04c418d80d70a45096e060859d03cf1edc85740718b3a030400f840f1c5a01c40f3852301c204e409b80fd054e042c8878fa3090a122c87c9125008e4ca20f3c0dd003e1674716840f00e2030409880fd054e042c9e7877b01ea0e942cb818fa7060a5a07ac88501ea122c242910081eb445c24890ee81831674307841d256e296c06094f3034e03d40c78e410129063e06d847f283d03d699b80f5092a183c20e81e7018209849d9885d120503e607e829d280a11c429140e18a16095200fc09b0ffe35bc070801f01360c74191806081c3026c00f89591a9a073404d80bd05ee007c95b8609083a53cc3c293d103f20dec3d787ab236e4874360814707b20f6c12d401f81f2026c05e86df003e03840c7831d064a2e2c2c3859117562ea43cd87390bfe0ca2192c321003e026c05e83f905ee4ffc192837506f60df460388eb1a010c9604d93ff064203e405e801f05ee0c9460383e11046161c61443258642026c05e83f91402026c2c88d9481f3007c04d80bd06420fe46a993ff185a0c745d6837b140216446ce401f8642366c04d841522de03a4a3d80bd05ee365c2ff801f075a199a070c321064a026c304822701f208a420a8d9b064e17b431385871a3a35340708d96864f0c7404d86090b2208a420a83f51a9a30946ca872b174d0c9604d80bd05ee0c8604d87ff1add0c762ce809a817b02f42bc87b5017908de9ff8be6817b164418e80bd0b0e4f4467640bd8642167429782370b324f445b7821919ba0c8c05e844b0d564ffc5f543238a3e23ca11bc52f0b3a4f443048b6f19e219341d58cb7198e1e641c3841508de2fac1148159036a511438c823712710c869e88cd2863b4f4467542d183e21b3c168431987f64de443f431587ee) (q (ReplayFast.packedGroup 6 0x3540b5815500aa53b407041558a464a9c0ba941281c303840aa899b02f20d2c02c417588f226b434e80fe82b31dec061405d80c206c40ac83fb05a635441ef880510b2017421340c385e219fc2c380af018600c209ec1b3004104762c886250c3e4e1a086c51d0a3600c2083cf111c4607aa080c6c30ba101f603e801e81ff0b2c4c5817513161bdc37e90d881fb0744812406780ce488c8ca81c481f30064009810c81eb142c00f40e781ce1bf437f906481cf419c380909681c7007c07390888187091c1e283c71bba4f240f140a587ee0fe411280fd0e81028e0b3837702f5026e9e88014811320bc00f4055897a03e400f404d8896007e00f8320805f3f24836401f83c2013400f802f0136309402a84470d9e23ec34586a710c202dc0a684fb18a654d40448375106232ca02ac0551b21026e05180558136013428f85eb12da0782026c1831b36026c2ce809b12b2353405283f9005e46b402a83e1084e21648ad880510ae455461285910b0e018c7808ba72a0e322c2f3826d0202013202ac09b0b3a0154071806080ab026c2ce8054814b00bc66e40a383c2026c2ce813d00c1015608e8ba6805f015401781e10146309405282fb07f6043c1f08681084e215c8aa8d910aca0fcc0fb809b0836181c1508fd901ca03d492d885301861b4c07f806281eb026c30389590f5e50e43d440a58136043c01b8b5707c2076c42c915b088e047464340a3805e078404d80a300aa0b8c64380a507de469407840a583fe026c2c889b68147026c0f08055021e0294031820d10ae455478080a281870fec43f8f0101d228946a640a588fa026a02ac1e1005e026c02a80a527fe2b5a052c09b00aa1e141fd93ff020e2acc1f080a52932198c751837515f212746a640a581364ffc0838ab307f6215c8aa8ddb08fa018a044c21f01350156612802f014a216404482a100aa2be48c28247016e07d48a340558136246c23e80548113026c027808912b23534487891b16f90226027809b083e0222052cc25005e2c74402881b016e07c420d8785009e0a8405280f507f6030a07ad15b12561b1c02784470136346c28f936503aa0ac2061d57f019902968ad84471082201404d8c8718c6147c07a844516ad00be1618183013607e49e88207163e12b43c28c2507c207c41088af922fa197c6a682fd07ee082c42b8859109a20148ad881b1aa2111c495802f014a1b243f280c28417026c9e8890f041508460c18b1f0136084442c821f9236028a108c09b100a21ec105c59d1565081e0f08357013507860c18d9a83b7026c18a80a283ab117407841b787061a120c1c1b7184a060c42c915b100a206c6a8892b22d202dc0a686c70e323b7468e95b31cc236542cb8ba683070f7c0c183fd03a906de8a081b7184a076c6c883fd0d01076e0c183fd01362c6c1f08ef90cf623ec8d68861020e0034212806106f635320dbc18307fa076c6a681b7163619ec00691ac83b706dc1fe818316361b3c3458473016e0dd41bb864b15f106de1fe8681036e076a0c1c20b03c2081c1ef81831a9a274418e80608307060c94b820a8307081c1ef820b0c06199c0f0810f07fa060c66d420b803e32220f0c09b0b3a081c1ef81e9003e32245d380dd0c062744ae986671a9a33748ee917d03c2215c44d8d1c840f026c9ff8c2483c3240440888592886381c783955503c21b64074834b239e104c6a641b7901a23ec402885907fa0f7c79891691256109438c86c706ea06dc4bf8d4d1236346a0edd4b51b2107568c88426836f003466d401188ea190431f84770022004c4ed419f8a8e19d40ea419b9fe63fc47e7931f20050586130816502f605841024179836e40d481684832061056e0c98058827b1ebc0bc859d12b2161c6388306823b25646a6837b0b0e018c0cb890f10b620040ed814d1fb1038e2c3806312b235341bd83f70f5e05e41f084fd190e1a0456b40a392b2353202acd4d0b3a038a002c5e70c020fec0f983e1063219ec213811d1cf652bc42b88590d9245541198805043e206c0cf819b014600bc002838b0f661f0402a829f098a20cc41a870d062e1fd2083d3ff006d038e0718c8881eb0f841be887b17a607dc7ec83f301ca05341ec82b705fa0842071c1e907f6038c07a8ba7020e13eca9a8663046e0dd49ff849d17f1041e42b91552b724ffc61440f580c62e9c1fd81e907c256e427e894122aa0dd442b842705f646b424e8af881c70fec07180630c022e9c72c95b9032a20448aa8745100a456c42b814d103645a4495820d016e1c643638edd15f1038e08780e312c62eac30082cd16d6256494b8bac81c70fec72c80e310222164adc95351a420dd434240e38bce0f844028207029a201411c85910099022623e808881bf15fc231404d83fe01346a8409f8bce04f42ef85e303de37bc0a7403b8076037c01840658382041a01dc3a5233a10441f59259054e042c9e7820b0132103c1e395e1021e038c3bd89c9238203243e7851d01ba011415e94c501ea027c01d806504f6056a064c139026e0324502420b81320e9454093ce81c70e9401b809901b204c409c95e1107a45049e7935f0a4626b4071823482030f7ca6c892b0e321b1c47e8e5f029a082c42940b58bce0f7c21394af10b21c64121404f86821e1420d944b06620a84174810107de02d413584b1009d) (ReplayFast.packedGroup 6 0x16c01895b304c5040601b829a816702cc0804211a20a08447d741158f6204520a0c1410469081610280ce849f17ac981424384861dec855424d8b0e187c312806700320524b084243924a027484190a3029a423a104c20921f908e61ca9228846b08d487b4237854e437211ad10d02aa3e82116c62b044b08bc0798aa4828308940a081611f19089687681751f3108863158078843f3dbc0b58f74842b087c10a817502d63e1210fd0df1f06060c87242159f0204f4870421182aa446a105d03502ea40ba0f0c7810429069eadc83e122aa215ca8c416982d205040b08f9282d33e740ba90f282473df48448155212902ce05985d081df07847b940d5a11242840a09094814b4e54282813880f3082c03c90810282423203cc16b02b241f2038c1b7019d0196838906f029a41d202bc1b702d9006e01080ef00620bec067803700c609dc00d875100e20e4c20b834305c6001406a93371e8606b402b80e90db21a7c53c825900de01e41fc80a5029e56cc369806503dd01e606783df084e215c42c8837100a0b7c2cb807881ab165c06a40ef80e200dc1c9809501de265200dc75900e200c400d80ae80e3033c092802100e200c413182fb024501c63ac80cf036e01c2093c129033a06fc2028ddb1b622042038c1a7024a033c0b4801500624cdc0ed826301d20df4038957f0fda165403e8179024d069e06781a70042005401881db085221644028d51039208160ab8262834f08140b4c0cf006e05a40ce8003019505a62f38343042200cc17b8005034e05a40ab817284230634094816f1ba606fa102c0cf04ee00dc00a8205031a04a40df819d27ba1554408420587ce000c212855510b1077603e81dc83af487c3c1417b8f620c02051c0a303fe06320adc01502b601120b2c08504c6059403e815703ae043c0cb872882cb02141bc957f1202160c05781ff0f62084c1ba810f00c623d40a9d315049502160428165040a56cc0bd408580b60214112815304c638040188803002a45540d081d127be05cc01b8290810b021402d420d8c8e4ebc9e9420ba11641fc0a6909684133e9c0aa911282c71ffc092410983922efc2c3806304124f5c085810907d2058c7f1420980c245045df8b9d156e2d6c5a282fb259e00120e4c793018b2efc0628125006e01842cc87af039203c436a820b00c625640e382092049082e28f85910561072630387af00c2228c01b806312b20724104c78b16b507261f4803712b2071c7e840c5977e049420e860f29e608a499b80370f0a01842f589590b321ebc3a681c9122e47ac75f93a50a8605240a384c70eda0312103c3fd005907fe051821d06f205ba0fac03b03c70bec01041d183423c041124035806a018a056c0ad03a1078684b818320fd077e14a829711c24e0c04440e1852a0a5c47080e083b70bec17c812883ab023c02c83770041074627484cc838716343aa41bd800e119a0dcd3191c8e04da0d7d0a1211205ac0a081af214d06ce2c885992819045e08b84090d0e1ffc5ce8909288606cc94b8162822f4ffc5a281b917020184204860301ba147c08b94690441045e40891551b62215c08b41b98ffe2e720d9c79304a22e3c1f2860303e61a1c2f387ff173a246c93a8377063e215c4958fe910961c74390915504660d3435a868905ae0882026c04d193906c601b802c835f576484a4199838622dc02241859106119a00fc497003d060e248801e82f3145c00f4175891e007a0b5c48d003d059e245801e82c3122400f4159890e007a0aac485003d0536241801e8283120400f413d8926007a06bc41501ad04861f182f481f317c415540c38c8e1aa205ec577024102d605e801480bb17b447f803d117d00fe0098184806f161c2c1813d016a00c401b8e09083a01740d7947b014600fc8a0927d0a521dfc839403f80ba00dc20e81af027a02d401882fb031205847fa4037827a02d402e81b3006e03e48a080f900620bec01f8141018610a20a0c00d014500fe0188109007e10ba01bc13d016a01740d9803701f3057c01882fb01aa0fec061842681ab06f40cc8208819703e40d040b5816a1d640d9805d0196057c05a841b002a163401080a3011e099421280f901aa059c72c822c81ab0bfc06a40f984be39640de40d590ae086c09240cb816a481c3708c0f0c91028e06580a2816b02d401940c390b2456c05340b5827a017427d885922b6160c053405d873a161c13b805d028203e42c382f7006501760a080f90b0e00542c6805d016a035406140b5800602d406740c3802a000c16d80c2828301743a4920725ba0b6207cc587027901762c5805c81870054030867b04aa0dec111405d8b0e017400a827680bb161c13b805d240e1d2416c86b10b1a017490380c305ca0b9c953860b0e9e160c6e6824d04d647442be85c70a7255cc011847f09a9030e02e92070e920b64061824f13b901762c3858d04ee005402e85832aba0504953930900660b3c44180f9030d05062c185870186163413b801500ba007c0a0814d060a1dec9268855105d050602e858d0e9e160c061801f082e4dd40dc814110aa1dec417414daaba182c3a7814d0fd20eec2be88bd0ef614e4ab9885522b905363f4857d0ee21a6a02ec58700ba077c13b40e1a706015202ec58704ee16342c38523003e05340d9874f002a05642c187bf00ba)))) (q (q (ReplayFast.packedGroup 6 0x4f3c01a806f0836000c1418091000609f4002803101ba1cf4098802b0ed61dec3d3409180060a0c0378035000a00c4027883d12de04dc1739207012901be002803100060a0c34c801523a601bc0648131096e012606e85228007000c00a800500620a2c04c8289009200dc092809f2392015c0678085009e151409386c70265015e002803107e603648a088b48093000c14486b10516012499080348093001401880150092040c067943f0f6e4efc4c4890100ae02440db94fb034102468628071012205ba04fc751082e00dc04f836e81471dec938409f86d60c24156409380361eda048c7b70066202c016408d87ce0de417f80e510f5020e00a81a102da25dc3a04003813e020c048837501261b1c04680cf004200540018472811b19a4143808c81271df4002803101260a1c39e4093804242ac83682f7058d024604180050062024c14382bb1bba0a84174812b0efa024204fc3a30105024e334800500620a1c049841b1c4612d40dd92eb01ba0ad43be87772411024e04983a30069024e8b590c481074c84146808301261acc15980050f6e00c409c8131094653140914093a6420014018828d01060acca0981390d66024c291408d800a00c44e582a50205020e1468545011a001401880dd0272043404f935f01da19bc12486ad0106463c1de80a31e22041c90482410e4e45942e087a881473b8c01a4083812600d408580830f85024e8a080050062006c01b8092813f001401880dd26be45043db876f003600dc4578093812a02140924091a0da42ac38090a0811b1acc8f3800500621acc356896f026e4a543bd814e810b00540028031006a028c0ad80372a95020e3a5900c80b3005402c407d831a080c0df40778be2473c0bf821680b3068446f8c9c807f0054022403d81b2111201ac02107c200f400a800500621edc01a810b02d20a9c17b80ab04ba027c44c86c70dfe0b1c39e80db048e0a1c13390e6806b00540228021007a00d4002803103e620f41cd80cf03aa0334047403d804204941f0801500ed00d600a803c803f00349354015800a0054018400d8126050a002c01f024a00ec0108091011e02bc20f810f0f6e00140068059015e107c080810f003e1edc3c980c5006a033c03183df06ee55d442c915b100a215c42283f705fe07c48b4892b0bce354440d823310661c7439086c902ba054405c803f0346052c3d982d5053e1cec1aa403f82ba1c8438e82ff07be0fdc0f8883310c608c439d835e803f007c10c803e803f007c010801f0122043c18080430d7221648ad87b7000a020c2ca86b910b6200403e817903ba4a6c08940838122029a021c1cd03fe0df400681a0807f007c08780050536007e048810f0106018c0e680c1019e081413180bb01a20be40bd808d010a007c1f5803f0d4e21ec17186c7100e24b44218043024226e411f950d0155010e1f581a90446092c2078042811b02ec06882f906860ea4046401f821e073406082050106024413180d102f6033c1808063010a1a9c43d86ff0e021bd44018809100e454443e880101ae0de410985950bfe01f400f87950abe076206bcff70efa3ffa021d1b50542070402182c081a3043c04180c10176018c0228091039a08147fa800d10ea404c0cb8058817750fc060810f0602020c0318263019e065430087b104e602ea060c091021e0c040418063039a25441c48285038e034480982f90f620b141ba80c102a5034604189510712043c180806304c606a44dc811481070404041800d039a02444a88085019e01642ca816481070114041943f0201020e0d8809103e6073420486031542016406b803305e6023c0c982ff1022204c8aa949d108e215c36c83530cc60964010840d05d60a6404140c1a59e0302002c0050062078c018809101a2049401b80630042069c0d083e106fa00dc0cc4005806e018c0188091019e006c00282fb03ea08740b7819d031a0a14200860101750016018809102be006c067803700c60084132842710ae21648aa880503a255e40028c9d0b2e032a002c5a9000905a60858236829f05a41044143808e04e2072c21b1005035e9098058811b0974006824a80ef00b4010805913a2011202dd0c9029a431a024c2a504764c4201ec27304f20672007c1c7050a406480e814d202d0036006860f2b1a0034007801b0c1e1054252400d80ee003c2c1801500c600c44a880cf05c600ec092826310f6200c8a882050d4e1b1c006804906020e34ad5810b038224ec1a2803d04761d941ae4049829e23d4088400d811a003201ed46b01ad003e02d81ad05c2016c1f98015006208d40ed81ad04ee003c20a81c9006e018c0b883910ea21b64101803d06fa05dc3a084fb0bbe0f849f683f910ae39ec0be8837009100f611a801504ee003c0d681c9006e018c10181710db200c43a8805b07220fcc0ed84150852215c42c883722b600f40bb8741088e177c1fc817d1cf6012616e8fd901ca1b1c450818a807b0054018823503b609dc00781ad039200dc0318203085205c436c875100b610540fc885922b6215c41b839107e6111c326820f03de3f6407283f903160b74024803d0286207415f4203840619340b74143872209c40a141ad846a01de00a87b70601003ea3d80150602018c01881f5035a003c03b90632026157c3b38028846b254402dc015019e) (q (ReplayFast.packedGroup 6 0x19602b806500d6090c021803d01ad01ae02b86ff008600f402d406580ca010c0244065808644e437c90da8033010c35890a70032468402186b1009218d402b80650df2436c278803b00b5019600c91a100861ac4024863500ae44e4278803b00bb441c0a6911e8093012437886ff21b9012689b86f521ad00de2b680da8033006402480bb006e015c3589217009e00c4949876d0042017428287bf033d017602b80e2806f015c0e54019808600fc552801901f6013c05d8013083601ac3c28639013e04c4a8283cd077e0f4c059856b0a79006602b9309013e025c01b8aa501361e1431b8639009e010c060876d00621ac4949802101ce03742e384cd01b2006402e818700c9037631c8785013e025c02b930901821db4552809b00624a4c01086b1001e010c01b80af00cb019407e80dd1ffd039e0188021001e027c0278131033e1afc057403780d61e1404f804f00ae118c00480072416025c01b803f0ba100de02b804f08c6002c31c80370a7900f604f8057007900ee04f8057007503767fd814d1ff1036603d803f0012001c266809701b502b6096826e813f01ec01f8057013e02b431f80d9001e11d206cc043025e036402b812281af035c88d90f303063e7204fc00f013e036409780572bb2010c091409f81ba172c2e480d9025e015c0449381013d039637f8210813f11d423b8641002600ac29e40938126027c97040d781ae05340b38f9281bf00ac00785cb0b9202bc2b6819e81bb036c0218e9081b3013c02b88bb272a479c963863700de02b403d854f01b2036e00a85d081b30f041e982b881af3ebc0aa910481a308ac03040c7882a06d42b0405d8032031c02e40cf9ece3d940b58f68819b0a2445a40b9935a0334473800f0ef603ac05c40cd819a0014021802b0ef63d4407740cd808626b428880cd0ef602e2066c00d2545032e989856f026d032601981fd2319000e1278002818308b400140bb844a000a05cc221000502de1268002816b06cc00140b18212000a02ec05d0005019e0338002815f047400140ab81be000a053c0b10005028e0788002813f03cc001409d8b5a000a04cc6eb000502564b68002812708bc00140918aa2000a047d3a5000502362cd8002810f4ef40014085a2de000a041d31b000501f6302800280f7187c00140778afe000a03ac593000501c62c4800280df17a4001406b8c0e000a02cc6090005015e2908002809f147c00140498f5e000a022c62d0005010e3158002807f189400140358bda000a019c5eb000500c62ce800280430724001802101362efc08b8b5a805b4ffc001402b8b22000a010c0030616042c030851f177e41a4857802b004204d401680e9016a4f8c5a7402d85ee2e72015c7b50005008606e80608037006c0108fa502d63eb2010c18302ea449a00dd1031f2204f487d40178b32000a00ac0030b3207a2007c587000500160bc80f51641000e0028031000600841f58017081a0ea400781f701b246e400d960a801f033c00a80450042005c1d4840d001e000c01583b302da023410940178066005c01f8021000a00c48dc80cf001e000c01a8021000a00c48dc80cf0056003c43d880322a2511c01640178042003c0158005006200fc00b80cf0712505c02183e50092079c109889f03c901260158223113e083a021c003011d005e01f800f0006001400b8035830209ec0b64017807e00ac007815710f61a9c40186cf22a2005a010c00f006a000c00a8005006200840ce811b02de01c40fb83f300860a84209878d23ba353c07c881d04ea23bc369807a8087003c03a4021801e01d40078207006a000c01581cd002a0014018802100b203e40654021801e00b494b803480370834324400f800a00c4007938b003600dc001802b002a00840ce804300b20f8407c805700650086007938b009e008402483e5006e00ac00a837d00af0bdc0cc404f80920014018800f2716006c06c83f3006e105c01580571282237c019804f04a5015e0028031001e4e2c00d80d907e600dc20b800300560734094807d009f01dc6078104809300dc007800500624e2c001802b02de05cc0d382f70eb200ca01ec69d007700ec8ea400fa39200dc01581cd000600540e3803d0efe0212001c39d0006001401882471d62003c05b80d9025e033c073868a807b00ac002804f006100ee035823c802f511c088400f801e0fbc15d82b50626256a007c005006203748c283c722960014018800f00ae00d2007c02b039a0fbc00a8005006203748c283cd048e00ec001803d002e0e7401b809d051e572c8e0800e807b0014018834f003500ee9b180488057049401591410056001401887cf007900ae015803b0b1a01ba015c02b002a097c062943f00e3033c2f383e70006024c853802f20da1be444c402b805601c406281630f2600d2038c03b00df00140188095000a00c404c8003002d00ae2c681248007028c00180350056005401b8285038e1dec8124003800600140188057869e01c2001c00304fa015c051800304d209f414182810056033c049801b20da41ec7be808703a62624041404f82b64092024c00500620f5c0278034805700ac0018269009200ac1c980150d661ac43bd87750b2e061400280310866163400188e104fa0a0c0a7812b00ae24e404a4049800a00c404c86b30262012409b402b8ef6) (ReplayFast.packedGroup 6 0x6c1b786ba8013000c00b800f04b601e2002c003002e003c0188061000a009c0068009007e007412d801f842a074c10f8f7280130014007825b001201ec00a8027001a00140188061002e003c01580111cce074c6e44009800a005c00793e1003e0054013800d002e003c00288e100620184001802b001200b40fc8059002100b610a81d306de064402980f500c63e240ca804c804f005c7018004803b005c007800511a64c4c018802b006a00fcaae80cb00390036007800d002e5764002401f80be0012006c0050006005c007802b0012016c03d803f002a38e4008400b815e0514a1d81d680130014007825a800b005c00280010a4d001600180170012001400b80790ef64282004c003002e01e43bd80170059000e0328057002e003c018802b00060004021802700c60024006801f00161dac012c0290043163c812401f80c214140cf400b8006005401f807b00860194007802b09ca174400f800b0a7a50ec3878782803f000c00a806500f600fc27285d1005600c400780170012003401380010086119c31c853d002602840cf80b0801b005401f807b072a119c231863909ca01fa004c003002a00fc03d804300ca005c007802b001a10541148085003e0024272805c803f005401f807b0002005c015926b23fa139492b85d1018615b2006c00300f6000400b800f006200ac006802524d5003601880170006000403d800d00822372006c0170056063a001c031001e00840018059001a007c012ca3f044e08a420c9256803f00ac018800f002e0194010800300b2007c00681e92706119ca068463004a011412b94f2808b028414b4025806618e402c84eb09ee245c2b6853d0832310c11340038042016400f800d002e00ac001401f802e00ac3bd804523f9000e0018041082a02149c188ed24ad000ea06846301220264001400d80420164006801f082a031c114401f8042005c0159383003e013c31a809b2a5100860128020808f031439c8aae804b005c015914101390086018806d001e018c00b8057005600843bd8767004a0e5491481de804b00a4037855f20e2422c846834b027a3dc402080a100d20dbc0d58b8e804300c40368057002e00ac9c18071008e01040259247023e00840128ffb1eaa05847fe4021802e0082038c017005649ac233940d08c600cc04a91a1017d01be80c901d02b2406a036c017005602940198095001a5034027801f234203fa032c0650062530c00b802b2706003c0fc81c707820f3c19b8e391c3639744da8e6680d700040318e3901a639ca032c1fb03f2005c0159383001e00c40328395055a0714935807280cb0f241e7836d0ece3a4202bc00f0056005c02b405f801e005caec401d80c2001400e405d8ba2232405e878280b7033c1058183027a40b2010c05d0042016c0b08fae80bb44a488981671f4d016e0ac802080a70004070404f80020034233404580660112012c1e1004900660298019009e050401591fd006649ac023940f008a1dec029c04f0032014c7cc8fa102b23ea2029c053027a058488a4053a246059c8864027802a00fc03d937d0096154c27984e50956036c31c8027028a01c429e404f808642aa004c03f00f6118c23080090c7218dc4e984cd01b5009e0258145117e55ca00cc019004e3ddc0c190a2804f003caec401980d6013c03280532106017495390bf1d02016c70181cb207642a41a8805f104e20ac8f287fb0032156c03e856900ee528427b9383201e3f2c85c8e3b004e194c31a824523aa0c444404019839642a495390bf1c0640ec02f882d0fb63a0400c912300ae391c2a98feb201e046474b405d80ba420a035d08308ca02ac00391d50c6a01dc23040659e7a3c14336845080bb19b4aec91e1000e01dc233404f809e014e7c6800f00b9013e09e9083009e014c2328e810032015c2a9900b039e380c81b4053809e04f4740857300a6006484c4053a6fa07b2027c13d1d02013c00c805b00ba156c03b85710ae64e0c8549037208a574495380530cb642ec1a8805f104e20ac8f287fb048a52840d28311201604ec2e6405d8056015e23b805708e9016e0388075011a11dc02bc6350379013e03080750385006601f807b09ca006406d8569007b11dc23a801329bd00be884912102aa3ed2016c02f000200ac01680a480771a5433492c301464762017c00f000206e406a402d800200cc04a802b001a02d423386b123424dea010d11b027a3e7200cc06f00f6153c06d4001805600c40168001003201ac04f80210c460622010c001004200bc027809f007600f409886bf00da025c01f807b00861e043b580db01be024c8d1403d800200bc229804f013e04b40458097016d00ee0178001003201ac04f803b05120aea01dc781033d000601e804f135a006402d81eb0d7a015c01786c70002277c05c809f005a00ec01f807b0ed600c400787810042036c05780df0ada04b414480ad05060334041836903c2066c01480fd027e41c42af901480b7013c9e1403d808641b485586f5215d00be02d805d005e010c01e80b2805f017402d8057009e0064230804300ca02cc01780e51f5243fc0aa91148167012489a402f8086015c027801908c20174017824280cb016c833405d80b6015c02780b9214d016e02b804f0032118403280b9135a01ac01d805b0df20172035c04f25d5))) (q (ReplayFast.packedGroup 4 0xa40cf8051008d006e73e8e6d029a060c739825b1b9100360098005001201ec02180330006005c007802b01b600f4071400b80360014004804303ee004c0008003002e003c018802b001613a404383f101520034044401b8012010c0098003002e003c01580a70152038a005c00900f6001401980db00260054021800f0056002a009c01d0026003c00b8005001257643b5800100c6010c00180310052048c01085b90036019a00ec76b001e005c00495d90002018c0218003006200a409182390041004e3b58013001e005c00495d90002010c001801d0246173c01c401d8012003c00b876b2bb2000403180430049004e0078017000a0024aec876b002a01ec00080330d2a00ec00e810b23461b94263801301b603240fc83c9078201ac8c580812a19004e00280330006005c004803b0d2a007437284c70a06468c085800f2bb21dac0008015008600c401585cb0ada14f40578455002652ac0cf86bb005d007600b8005001200ec35886950ed601ec02180330006003c018802b0f26028c0478093018a1ba41e484c7290e140c06f853d0026261a00dc6ad0d6203dc02c81f9006605240a3873f0401003644092de8013002400b800f0ef6000c0d740098006005c00480551c06016c00f8017001e000c0048031018a1e4c02a88e127c2) (q (ReplayFast.packedGroup 3 0x4f4844849f1ef9001600080030efe1e0400b90a1214e056484a400180061dfc3c08017001e000412d9317000a012400c4005805600c4007801700f600fc00a80010006096c0028477000e11d431a8467007a1e04273801b01b5001623b8007002207f40fb81fb01a255740114001800a000c3b6802900021dfc007802100c5001600080030f02005c0078031005600140448009007e01ec51f81c708ce118c0fc863909ca00da004c391000500160018017001e0e4401c4003802e000c00480430026038c0048005001e005c001801300360034274800b0002018c02180310056238412d8e0308ee391c9f0955d06de) (ReplayFast.packedGroup 0 0x80030efe1e0400b800f0056001485090a702d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36468 : (runProg 6 (evenMask 217) (s36468,get4 s36468 0) p36468).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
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
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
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
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h39 h56 h62 h64 h80 h84 h86 h88 h103 h108 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u22 := (R u86 Z1095 86)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s36468 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3434,(R (R Z7197 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z688,Z4430,Z688,Z688⟩,⟨(R u29 Z1565 29),Z5122,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2395 45),Z6118,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z163,Z3671,(R (R Z7447 u16 16) u80 80),Z163⟩,⟨(R u84 Z1024 84),(R (R Z4628 u39 39) u103 103),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1819,Z5262,Z1819,Z1819⟩,⟨(R u49 Z2576 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z343,Z3882,Z7755,Z343⟩,⟨Z1278,Z4837,Z1278,Z1278⟩,⟨Z1974,Z5588,Z1974,Z1974⟩,⟨(R u56 Z2856 56),Z6546,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z504,Z4117,Z504,Z504⟩,⟨Z1440,(R (R Z4983 u39 39) u103 103),Z1440,Z1440⟩,⟨(R u108 Z2270 108),(R (R Z5727 u39 39) u103 103),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z6829,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,(R (R Z7303 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z748 u16 16),Z4470,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1627 u16 16),Z5147,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u108 Z2467 108),Z6184,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z189,Z3739,(R (R (R Z7467 u16 16) u64 64) u80 80),Z189⟩,⟨(R u93 (R u86 Z1070 86) 93),Z4706,(R u93 (R u86 Z1070 86) 93),(R u93 (R u86 Z1070 86) 93)⟩,⟨(R u108 Z1849 108),(R (R Z5287 u39 39) u103 103),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2615 113),Z6368,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z369,Z3994,(R Z7796 u64 64),Z369⟩,⟨Z1328,(R (R Z4868 u39 39) u103 103),Z1328,Z1328⟩,⟨Z2074,Z5611,Z2074,Z2074⟩,⟨(R u62 Z2964 62),Z6588,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z531,Z4156,Z531,Z531⟩,⟨(R u84 Z1456 84),Z5006,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u108 Z2290 108),Z5782,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨Z3245,Z6858,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3564,(R (R Z7401 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R (R Z905 u20 20) u22 22),Z4516,(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5172,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2512 113),(R Z6248 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z265,Z3793,(R Z7634 u88 88),Z265⟩,⟨(R (R u86 Z1147 86) u88 88),Z4755,(R (R u86 Z1147 86) u88 88),(R (R u86 Z1147 86) u88 88)⟩,⟨(R u45 Z1879 45),Z5521,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2720 113),Z6436,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4048,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1359,Z4911,Z1359,Z1359⟩,⟨Z2144,Z5654,Z2144,Z2144⟩,⟨(R Z3022 u60 60),Z6660,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z558,Z4208,Z558,Z558⟩,⟨(R u93 Z1487 93),Z5037,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2319 109),(R (R Z5831 u39 39) u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3321,(R (R Z6940 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3619,(R (R (R Z7424 u16 16) u80 80) u88 88),(R u1 Z103 1)⟩,⟨(R Z957 u20 20),(R (R Z4558 u39 39) u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1759,Z5236,Z1759,Z1759⟩,⟨(R u49 Z2529 49),(R (R Z6300 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z291,Z3854,Z7691,Z291⟩,⟨Z1172,Z4783,Z1172,Z1172⟩,⟨Z1948,(R (R Z5551 u39 39) u103 103),Z1948,Z1948⟩,⟨Z2828,(R Z6484 u88 88),Z2828,Z2828⟩⟩,⟨⟨Z478,Z4080,Z478,Z478⟩,⟨Z1394,Z4932,Z1394,Z1394⟩,⟨(R Z2210 u44 44),(R (R Z5682 u39 39) u103 103),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z3079 124),Z6761,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z594,Z4370,Z594,Z594⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5102,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2336 45),Z6046,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3373,(R (R Z7076 u16 16) u80 80),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3455,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z20 65)⟩,⟨(R Z695 u16 16),(R (R Z4439 u39 39) u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1569 29),Z5129,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2412 109),Z6132,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z167 u20 20),Z3677,(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z167 u20 20)⟩,⟨(R u84 Z1031 84),(R (R Z4648 u39 39) u103 103),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1825,(R (R Z5269 u39 39) u103 103),Z1825,Z1825⟩,⟨(R u49 Z2586 49),(R (R Z6340 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z350 u103 103),Z3886,(R Z7768 u64 64),(R Z350 u103 103)⟩,⟨(R u93 Z1292 93),Z4842,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2041,Z5592,Z2041,Z2041⟩,⟨(R (R u56 Z2866 56) u64 64),Z6556,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z508,Z4122,Z508,Z508⟩,⟨(R u84 Z1444 84),Z4991,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u108 Z2275 108),Z5737,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6840,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3501,(R Z7352 u64 64),(R u1 Z37 1)⟩,⟨(R Z773 u80 80),Z4476,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5151,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨Z2475,Z6196,Z2475,Z2475⟩⟩,⟨⟨(R u1 Z207 1),Z3759,(R (R Z7481 u16 16) u80 80),(R u1 Z207 1)⟩,⟨(R u93 Z1083 93),Z4734,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1854,Z5298,Z1854,Z1854⟩,⟨Z2628,(R Z6404 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z380,Z4008,(R Z7807 u64 64),Z380⟩,⟨Z1341,(R (R Z4876 u39 39) u103 103),Z1341,Z1341⟩,⟨(R (R Z2080 u103 103) u120 120),Z5619,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u124 Z2976 124),(R Z6600 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z541,Z4162,Z541,Z541⟩,⟨(R u29 Z1468 29),Z5014,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2301 45),(R (R Z5795 u39 39) u103 103),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3260,Z6869,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3581,(R (R Z7407 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u86 (R u84 Z921 84) 86),(R (R Z4524 u39 39) u103 103),(R u86 (R u84 Z921 84) 86),(R u86 (R u84 Z921 84) 86)⟩,⟨Z1712,Z5182,Z1712,Z1712⟩,⟨(R u113 Z2516 113),Z6258,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3808,(R (R Z7659 u64 64) u88 88),(R u86 Z276 86)⟩,⟨Z1152,(R (R Z4760 u39 39) u103 103),Z1152,Z1152⟩,⟨(R u109 Z1906 109),Z5525,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u62 (R u56 Z2736 56) 62),(R Z6452 u88 88),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R u65 Z447 65),Z4055,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1369,Z4915,Z1369,Z1369⟩,⟨(R Z2157 u44 44),Z5658,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 Z3028 124),Z6692,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z562,Z4219,Z562,Z562⟩,⟨(R u93 Z1491 93),Z5050,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2323 109),(R (R Z5970 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3327,(R Z7015 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,(R (R (R Z7430 u16 16) u80 80) u88 88),(R u65 Z117 65)⟩,⟨(R u84 Z967 84),Z4569,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1763,Z5241,Z1763,Z1763⟩,⟨(R u113 Z2549 113),(R (R Z6308 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z300,Z3861,Z7733,Z300⟩,⟨(R Z1195 u88 88),Z4816,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1954,Z5558,Z1954,Z1954⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z6492 u64 64) u88 88),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z489,Z4085,Z489,Z489⟩,⟨Z1407,Z4968,Z1407,Z1407⟩,⟨(R u108 Z2217 108),Z5697,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u124 Z3085 124),Z6773,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u108 Z606 108),Z4385,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u93 Z1527 93),Z5106,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2356 109),Z6064,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3385,(R Z7151 u64 64),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3462,(R Z7291 u64 64),(R u65 Z24 65)⟩,⟨(R Z719 u80 80),Z4446,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1583 93),Z5133,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2435,Z6146,Z2435,Z2435⟩⟩,⟨⟨Z178,Z3712,(R (R Z7458 u16 16) u80 80),Z178⟩,⟨(R (R u84 Z1038 84) u88 88),Z4655,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1834,Z5276,Z1834,Z1834⟩,⟨(R u49 Z2590 49),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z354,Z3973,Z7774,Z354⟩,⟨Z1307,Z4850,Z1307,Z1307⟩,⟨(R u56 Z2046 56),(R (R Z5600 u39 39) u103 103),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u113 Z2928 113),(R Z6566 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z513,Z4136,Z513,Z513⟩,⟨(R u124 (R u84 Z1448 84) 124),Z4995,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u124 (R u108 Z2280 108) 124),(R (R Z5753 u39 39) u103 103),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z6846,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3517,Z7362,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4484 u39 39) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5158,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2497 49),Z6210,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3763,(R (R Z7486 u16 16) u80 80),(R u65 Z233 65)⟩,⟨(R u86 Z1139 86),Z4740,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨(R u108 Z1858 108),Z5510,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6414,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4016,(R Z7817 u64 64),(R (R Z400 u80 80) u88 88)⟩,⟨Z1348,Z4884,Z1348,Z1348⟩,⟨(R u109 Z2110 109),(R (R Z5626 u39 39) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2992,Z6614,Z2992,Z2992⟩⟩,⟨⟨Z546,Z4186,Z546,Z546⟩,⟨(R u29 Z1473 29),Z5022,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2306 45),Z5802,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3297 124),(R Z6877 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3595,(R (R Z7413 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R u84 Z925 84),Z4533,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1735,Z5224,Z1735,Z1735⟩,⟨(R u113 Z2521 113),Z6272,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u86 Z283 86),Z3829,(R (R Z7666 u64 64) u88 88),(R u86 Z283 86)⟩,⟨Z1158,Z4771,Z1158,Z1158⟩,⟨Z1934,Z5533,Z1934,Z1934⟩,⟨(R u62 Z2751 62),(R Z6460 u88 88),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z465,Z4070,Z465,Z465⟩,⟨Z1380,Z4924,Z1380,Z1380⟩,⟨(R u108 Z2176 108),Z5667,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 Z3032 124),(R (R Z6716 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z568,(R (R Z4224 u39 39) u103 103),Z568,Z568⟩,⟨(R u93 Z1495 93),Z5062,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2328 109),Z5998,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3335,(R (R Z7053 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3642,(R (R Z7435 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u84 Z971 84),Z4596,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1789,Z5248,Z1789,Z1789⟩,⟨(R u113 Z2553 113),(R (R Z6313 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z321,Z3874,Z7739,Z321⟩,⟨(R Z1199 u88 88),Z4821,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1962,(R (R Z5565 u39 39) u103 103),Z1962,Z1962⟩,⟨(R u56 Z2841 56),Z6516,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z496,(R (R Z4092 u39 39) u103 103),Z496,Z496⟩,⟨Z1411,Z4972,Z1411,Z1411⟩,⟨(R u108 Z2223 108),Z5710,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u124 (R u108 Z3090 108) 124),(R (R Z6784 u16 16) u80 80),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4402,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1532 93),Z5110,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2362 109),Z6078,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3397,(R (R Z7173 u16 16) u80 80),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3488,(R (R Z7298 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z724,Z4452,Z724,Z724⟩,⟨(R u93 Z1593 93),(R (R Z5140 u39 39) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6173 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u84 Z184 84),Z3722,(R (R Z7463 u16 16) u80 80),(R u84 Z184 84)⟩,⟨Z1042,Z4672,Z1042,Z1042⟩,⟨Z1845,Z5280,Z1845,Z1845⟩,⟨(R u113 Z2605 113),Z6358,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z360,Z3980,Z7785,Z360⟩,⟨Z1321,Z4858,Z1321,Z1321⟩,⟨(R u56 Z2050 56),Z5607,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2946,Z6578,Z2946,Z2946⟩⟩,⟨⟨Z524,Z4146,Z524,Z524⟩,⟨(R u124 Z1452 124),Z5002,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 (R u108 Z2285 108) 124),(R (R Z5763 u39 39) u103 103),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6851,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3538,(R Z7376 u64 64),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4494,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5165 u39 39) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2508 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z249,Z3769,Z7552,Z249⟩,⟨(R (R u86 Z1143 86) u88 88),Z4744,(R (R u86 Z1143 86) u88 88),(R (R u86 Z1143 86) u88 88)⟩,⟨(R u108 Z1862 108),Z5514,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2705 u61 61),Z6426,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4023,(R Z7845 u64 64),(R (R Z405 u80 80) u88 88)⟩,⟨Z1355,Z4907,Z1355,Z1355⟩,⟨(R u109 Z2122 109),Z5633,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3018,Z6624,Z3018,Z3018⟩⟩,⟨⟨Z554,Z4202,Z554,Z554⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5029 u39 39) u103 103),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2315 109),(R (R Z5818 u39 39) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3317,(R (R (R Z6934 u16 16) u80 80) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3615,(R (R Z7419 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z936,Z4550,Z936,Z936⟩,⟨Z1750,Z5228,Z1750,Z1750⟩,⟨(R u49 Z2525 49),Z6288,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u86 Z287 86),Z3848,(R Z7678 u88 88),(R u86 Z287 86)⟩,⟨Z1167,Z4775,Z1167,Z1167⟩,⟨Z1943,Z5537,Z1943,Z1943⟩,⟨Z2787,(R Z6472 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z472,Z4074,Z472,Z472⟩,⟨Z1386,Z4928,Z1386,Z1386⟩,⟨Z2187,Z5675,Z2187,Z2187⟩,⟨Z3038,Z6753,Z3038,Z3038⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4232,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u93 Z1499 93),Z5066,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6030,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3352,(R (R Z7071 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z139,Z3651,(R (R Z7442 u16 16) u80 80),Z139⟩,⟨(R u84 Z1017 84),Z4620,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1814 u103 103),Z5253,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2557 113),(R (R Z6320 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z331,Z3878,Z7744,Z331⟩,⟨(R u56 Z1211 56),Z4828,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1969,Z5572,Z1969,Z1969⟩,⟨(R u56 Z2847 56),Z6534,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z500,Z4100,Z500,Z500⟩,⟨Z1416,Z4979,Z1416,Z1416⟩,⟨Z2233,Z5720,Z2233,Z2233⟩,⟨(R u124 (R u108 Z3094 108) 124),(R (R Z6789 u16 16) u80 80),(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4425,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1555 29),Z5117,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2383 45),Z6106,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3422,(R (R Z7192 u16 16) u80 80),Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3451,(R (R Z7198 u16 16) u80 80),(R u1 Z15 1)⟩,⟨Z689,Z4431,Z689,Z689⟩,⟨(R u29 Z1566 29),Z5126,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2398 45),Z6120,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R Z164 u20 20),Z3672,(R (R Z7448 u16 16) u80 80),(R Z164 u20 20)⟩,⟨(R u84 Z1025 84),(R (R Z4631 u39 39) u103 103),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1821,Z5263,Z1821,Z1821⟩,⟨(R u49 Z2577 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z347,Z3883,Z7757,Z347⟩,⟨(R u93 Z1281 93),Z4838,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1975,Z5589,Z1975,Z1975⟩,⟨(R u56 Z2859 56),Z6548,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z505,Z4118,Z505,Z505⟩,⟨(R u84 Z1441 84),Z4985,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u124 (R u108 Z2271 108) 124),(R (R Z5731 u39 39) u103 103),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u124 Z3100 124),Z6831,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3496,(R (R Z7305 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z750,Z4471,Z750,Z750⟩,⟨(R Z1628 u64 64),Z5148,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2469,(R Z6186 u88 88),Z2469,Z2469⟩⟩,⟨⟨(R u1 Z195 1),Z3741,(R (R Z7474 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R u93 (R u86 Z1076 86) 93),Z4707,(R u93 (R u86 Z1076 86) 93),(R u93 (R u86 Z1076 86) 93)⟩,⟨Z1850,(R (R Z5291 u39 39) u103 103),Z1850,Z1850⟩,⟨(R u113 Z2616 113),Z6386,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z372,Z3998,Z7803,Z372⟩,⟨Z1330,Z4869,Z1330,Z1330⟩,⟨(R (R Z2077 u103 103) u120 120),Z5616,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u62 Z2965 62),Z6592,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z532,(R (R Z4158 u39 39) u103 103),Z532,Z532⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5007,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u45 Z2297 45),(R (R Z5789 u39 39) u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3246,Z6859,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3566,(R (R Z7402 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R (R Z906 u20 20) u22 22),Z4520,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5173,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2513 113),Z6252,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3794,(R Z7641 u88 88),(R Z270 u22 22)⟩,⟨Z1148,Z4756,Z1148,Z1148⟩,⟨(R u45 Z1880 45),Z5522,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2726 113),Z6440,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4050,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1360,Z4912,Z1360,Z1360⟩,⟨Z2146,(R (R Z5655 u39 39) u103 103),Z2146,Z2146⟩,⟨(R Z3023 u60 60),Z6666,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z559,Z4210,Z559,Z559⟩,⟨(R u93 Z1488 93),Z5041,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2320 109),Z5838,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3323,(R (R Z6941 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3620,(R (R (R Z7425 u16 16) u80 80) u88 88),(R u1 Z104 1)⟩,⟨(R Z958 u20 20),(R (R Z4559 u39 39) u103 103),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1760,Z5237,Z1760,Z1760⟩,⟨(R u49 Z2530 49),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u86 Z292 86),Z3855,Z7697,(R u86 Z292 86)⟩,⟨Z1173,Z4813,Z1173,Z1173⟩,⟨Z1950,Z5552,Z1950,Z1950⟩,⟨Z2831,(R Z6486 u88 88),Z2831,Z2831⟩⟩,⟨⟨Z483,Z4081,Z483,Z483⟩,⟨Z1400,Z4936,Z1400,Z1400⟩,⟨(R Z2211 u44 44),(R (R Z5686 u39 39) u103 103),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 (R u108 Z3081 108) 124),(R (R Z6764 u16 16) u80 80),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R u108 Z595 108),Z4374,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u29 Z1506 29),Z5103,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6050,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3375,(R (R Z7078 u16 16) u80 80),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3456,Z7267,(R u65 Z21 65)⟩,⟨Z696,(R (R Z4440 u39 39) u103 103),Z696,Z696⟩,⟨(R u93 Z1580 93),(R (R Z5130 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2420 109),Z6134,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u84 Z173 84),Z3707,(R (R Z7453 u16 16) u80 80),(R u84 Z173 84)⟩,⟨(R u84 Z1035 84),Z4650,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1828,Z5270,Z1828,Z1828⟩,⟨(R u49 Z2587 49),(R (R Z6341 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z351 u103 103),Z3902,Z7770,(R Z351 u103 103)⟩,⟨(R u93 Z1293 93),Z4844,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 Z2042 56),Z5593,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u49 Z2895 49),Z6558,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z509,Z4123,Z509,Z509⟩,⟨Z1445,Z4992,Z1445,Z1445⟩,⟨(R u124 (R u108 Z2276 108) 124),Z5738,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z6842,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3503,Z7353,(R u1 Z38 1)⟩,⟨(R Z774 u80 80),Z4478,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5152,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u108 Z2478 108),Z6200,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R u65 Z221 65),Z3760,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z221 65)⟩,⟨(R u86 Z1128 86),Z4737,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u108 Z1855 108),Z5302,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6408,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z383,Z4010,Z7808,Z383⟩,⟨Z1342,(R (R Z4877 u39 39) u103 103),Z1342,Z1342⟩,⟨(R (R Z2081 u103 103) u120 120),Z5620,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u124 Z2986 124),Z6606,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z543,Z4164,Z543,Z543⟩,⟨(R u29 Z1469 29),Z5015,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2302 45),Z5796,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3261,Z6870,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3585,(R (R Z7409 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u86 (R u84 Z922 84) 86),Z4525,(R u86 (R u84 Z922 84) 86),(R u86 (R u84 Z922 84) 86)⟩,⟨Z1723,Z5186,Z1723,Z1723⟩,⟨(R u113 Z2517 113),Z6260,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z277,Z3823,(R Z7661 u88 88),Z277⟩,⟨Z1153,Z4761,Z1153,Z1153⟩,⟨(R u109 Z1917 109),Z5526,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u62 Z2742 62),(R Z6454 u88 88),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z455,Z4056,Z455,Z455⟩,⟨Z1370,Z4916,Z1370,Z1370⟩,⟨(R Z2158 u44 44),Z5662,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 Z3029 124),Z6696,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z563,Z4220,Z563,Z563⟩,⟨(R u93 Z1492 93),Z5059,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2324 109),(R (R Z5972 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3328,Z7022,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3637,(R (R (R Z7432 u16 16) u80 80) u88 88),(R u65 Z118 65)⟩,⟨(R u84 Z968 84),(R (R Z4591 u39 39) u103 103),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1765,Z5242,Z1765,Z1765⟩,⟨(R u113 Z2550 113),(R (R Z6309 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z308,Z3866,Z7735,Z308⟩,⟨(R Z1196 u88 88),Z4817,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1957,(R (R Z5559 u39 39) u103 103),Z1957,Z1957⟩,⟨(R (R Z2837 u103 103) u120 120),Z6500,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z491,Z4087,Z491,Z491⟩,⟨Z1408,Z4969,Z1408,Z1408⟩,⟨(R u108 Z2218 108),Z5701,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u124 (R u108 Z3086 108) 124),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨(R u108 Z607 108),Z4388,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u93 (R u86 Z1528 86) 93),(R (R Z5107 u39 39) u103 103),(R u93 (R u86 Z1528 86) 93),(R u93 (R u86 Z1528 86) 93)⟩,⟨(R u109 Z2357 109),Z6066,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3392,Z7158,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3463,(R (R (R Z7295 u16 16) u80 80) u88 88),(R u65 Z25 65)⟩,⟨(R Z720 u80 80),Z4449,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1590 93),Z5137,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6154,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨(R u84 Z179 84),Z3716,(R (R Z7459 u16 16) u80 80),(R u84 Z179 84)⟩,⟨(R u84 Z1039 84),Z4656,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1837,(R (R Z5277 u39 39) u103 103),Z1837,Z1837⟩,⟨(R u49 Z2591 49),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z356,Z3974,(R Z7775 u64 64),Z356⟩,⟨Z1310,(R (R Z4851 u39 39) u103 103),Z1310,Z1310⟩,⟨(R u56 Z2047 56),Z5601,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u113 Z2933 113),(R Z6568 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z518,Z4138,Z518,Z518⟩,⟨(R u124 Z1449 124),Z4996,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u108 Z2281 108),Z5760,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3211,(R Z6847 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3521,Z7364,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4486,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5159,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2505 49),Z6218,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3764,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z239 65)⟩,⟨(R u86 Z1140 86),Z4741,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨(R u108 Z1859 108),Z5511,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6416,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4019 u39 39) u103 103),Z7833,(R Z402 u88 88)⟩,⟨Z1350,Z4888,Z1350,Z1350⟩,⟨(R u109 Z2115 109),(R (R Z5627 u39 39) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2997 u126 126),Z6616,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z548,Z4187,Z548,Z548⟩,⟨(R u29 Z1474 29),Z5023,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z5806,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3300,(R Z6880 u64 64),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3596,(R (R Z7414 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R u86 Z926 86),Z4534,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1736,Z5225,Z1736,Z1736⟩,⟨Z2522,Z6278,Z2522,Z2522⟩⟩,⟨⟨Z284,Z3830,(R Z7673 u88 88),Z284⟩,⟨Z1160,Z4772,Z1160,Z1160⟩,⟨Z1936,(R (R Z5534 u39 39) u103 103),Z1936,Z1936⟩,⟨(R u86 Z2770 86),(R Z6462 u88 88),(R u86 Z2770 86),(R u86 Z2770 86)⟩⟩,⟨⟨Z466,Z4071,Z466,Z466⟩,⟨Z1381,Z4925,Z1381,Z1381⟩,⟨(R u108 Z2177 108),Z5671,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u124 Z3033 124),(R (R Z6733 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z573,Z4226,Z573,Z573⟩,⟨(R u93 Z1496 93),Z5063,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2329,Z6008,Z2329,Z2329⟩,⟨Z3337,(R Z7067 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3644,(R (R Z7436 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z979,Z4600,Z979,Z979⟩,⟨Z1799,Z5249,Z1799,Z1799⟩,⟨(R u113 Z2554 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3875,(R Z7740 u64 64),(R Z323 u39 39)⟩,⟨Z1200,Z4825,Z1200,Z1200⟩,⟨Z1963,Z5566,Z1963,Z1963⟩,⟨(R u56 Z2843 56),Z6520,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z497,Z4094,Z497,Z497⟩,⟨Z1412,Z4973,Z1412,Z1412⟩,⟨(R u108 Z2224 108),(R (R Z5717 u39 39) u103 103),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u124 Z3091 124),(R (R Z6785 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4404,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 (R u86 Z1534 86) 93),Z5114,(R u93 (R u86 Z1534 86) 93),(R u93 (R u86 Z1534 86) 93)⟩,⟨(R u109 Z2364 109),Z6086,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3399,(R (R Z7189 u16 16) u80 80),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3489,(R (R Z7299 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z745 u16 16),Z4466,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1594 93),Z5141,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z6174 u16 16) u80 80),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z185,Z3733,(R (R Z7464 u16 16) u80 80),Z185⟩,⟨(R u29 Z1056 29),Z4676,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u108 Z1846 108),Z5284,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2612 113),Z6360,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z363,Z3983,(R Z7786 u64 64),Z363⟩,⟨Z1322,Z4859,Z1322,Z1322⟩,⟨Z2067,Z5608,Z2067,Z2067⟩,⟨(R u62 Z2952 62),Z6580,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z525,Z4148,Z525,Z525⟩,⟨(R u84 Z1453 84),Z5003,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u108 Z2286 108),(R (R Z5767 u39 39) u103 103),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R Z3237 u61 61),Z6852,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3540,Z7383,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4496,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5166 u39 39) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2509 113),Z6238,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z256,Z3771,Z7607,Z256⟩,⟨(R (R u86 Z1144 86) u88 88),Z4750,(R (R u86 Z1144 86) u88 88),(R (R u86 Z1144 86) u88 88)⟩,⟨Z1863,Z5515,Z1863,Z1863⟩,⟨(R u113 Z2708 113),Z6428,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z406,Z4030,Z406,Z406⟩,⟨Z1356,Z4908,Z1356,Z1356⟩,⟨(R u109 Z2128 109),Z5638,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3019,(R Z6628 u64 64),Z3019,Z3019⟩⟩,⟨⟨Z555,Z4203,Z555,Z555⟩,⟨(R u93 Z1484 93),(R (R Z5030 u39 39) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2316 109),(R (R Z5822 u39 39) u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3318,(R (R Z6936 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3616,(R (R Z7421 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z953,Z4552,Z953,Z953⟩,⟨Z1752,Z5229,Z1752,Z1752⟩,⟨(R u49 Z2526 49),(R (R Z6293 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z288,Z3849,(R (R Z7681 u64 64) u88 88),Z288⟩,⟨Z1169,(R (R Z4776 u39 39) u103 103),Z1169,Z1169⟩,⟨Z1945,Z5542,Z1945,Z1945⟩,⟨(R u56 Z2791 56),(R Z6476 u88 88),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z475,Z4075,Z475,Z475⟩,⟨Z1388,(R (R Z4929 u39 39) u103 103),Z1388,Z1388⟩,⟨Z2189,Z5679,Z2189,Z2189⟩,⟨Z3042,Z6754,Z3042,Z3042⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4250,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1500,Z5067,Z1500,Z1500⟩,⟨(R u45 Z2333 45),Z6034,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3357,(R (R Z7072 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z141,Z3652,(R (R (R Z7443 u16 16) u64 64) u80 80),Z141⟩,⟨(R u84 Z1018 84),(R (R Z4623 u39 39) u103 103),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1815,Z5257,Z1815,Z1815⟩,⟨(R u113 Z2558 113),(R (R Z6325 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z332,Z3879,Z7746,Z332⟩,⟨(R u56 Z1221 56),Z4829,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1971,Z5576,Z1971,Z1971⟩,⟨(R u56 Z2850 56),Z6536,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z501,Z4101,Z501,Z501⟩,⟨Z1419,Z4980,Z1419,Z1419⟩,⟨Z2235,Z5724,Z2235,Z2235⟩,⟨(R u124 (R u108 Z3095 108) 124),(R (R Z6791 u16 16) u80 80),(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4426,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1556 29),Z5118,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2385 45),Z6108,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3427,(R (R Z7193 u16 16) u80 80),Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3452,(R (R Z7199 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z692 u16 16),Z4432,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1567 29),Z5127,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2409 109),(R Z6122 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z165 u20 20),Z3674,(R (R Z7449 u16 16) u80 80),(R Z165 u20 20)⟩,⟨(R u84 Z1029 84),(R (R Z4632 u39 39) u103 103),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1822,Z5267,Z1822,Z1822⟩,⟨(R u49 Z2578 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z348 u103 103),Z3884,(R Z7758 u64 64),(R Z348 u103 103)⟩,⟨(R u93 Z1286 93),Z4840,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1976,(R (R Z5590 u39 39) u103 103),Z1976,Z1976⟩,⟨(R (R u56 Z2864 56) u64 64),Z6552,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z506,Z4119,Z506,Z506⟩,⟨Z1442,Z4986,Z1442,Z1442⟩,⟨(R u108 Z2272 108),Z5732,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6833,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨Z35,Z3498,(R (R (R Z7306 u16 16) u64 64) u80 80),Z35⟩,⟨(R Z771 u80 80),Z4472,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5149 u39 39) u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u108 Z2472 108),Z6192,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R u1 Z200 1),Z3756,(R (R Z7477 u16 16) u80 80),(R u1 Z200 1)⟩,⟨(R u93 (R u86 Z1077 86) 93),Z4708,(R u93 (R u86 Z1077 86) 93),(R u93 (R u86 Z1077 86) 93)⟩,⟨Z1851,Z5293,Z1851,Z1851⟩,⟨(R u113 Z2617 113),Z6392,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4002,Z7804,(R Z377 u16 16)⟩,⟨Z1335,Z4871,Z1335,Z1335⟩,⟨(R Z2078 u103 103),(R (R Z5617 u39 39) u103 103),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R Z2970 u60 60),Z6594,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z536,(R (R Z4159 u39 39) u103 103),Z536,Z536⟩,⟨(R u124 Z1458 124),Z5011,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2298 45),(R (R Z5790 u39 39) u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3258,Z6861,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3572,(R (R Z7403 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R Z907 u20 20),(R (R Z4522 u39 39) u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5177,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2514 113),Z6254,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3797,(R (R Z7642 u64 64) u88 88),(R Z273 u22 22)⟩,⟨Z1149,Z4757,Z1149,Z1149⟩,⟨(R Z1894 u39 39),Z5523,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2731,Z6444,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z441 65),Z4051,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1362,(R (R Z4913 u39 39) u103 103),Z1362,Z1362⟩,⟨Z2153,Z5656,Z2153,Z2153⟩,⟨(R Z3024 u60 60),Z6676,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z560,Z4212,Z560,Z560⟩,⟨(R u93 Z1489 93),Z5042,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2321 109),Z5846,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3325,(R (R Z6944 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,(R (R (R Z7426 u16 16) u80 80) u88 88),(R u65 Z115 65)⟩,⟨(R Z959 u20 20),(R (R Z4560 u39 39) u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1761,Z5238,Z1761,Z1761⟩,⟨(R u49 Z2531 49),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u86 Z293 86),Z3856,Z7706,(R u86 Z293 86)⟩,⟨Z1187,Z4814,Z1187,Z1187⟩,⟨Z1951,Z5553,Z1951,Z1951⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6488 u88 88),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z486,Z4083,Z486,Z486⟩,⟨Z1402,Z4966,Z1402,Z1402⟩,⟨(R Z2212 u44 44),Z5688,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3083 124),Z6769,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u108 Z600 108),Z4378,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5104,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2338 45),(R Z6054 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3378,(R (R Z7080 u16 16) u80 80),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3458,(R Z7271 u64 64),(R u65 Z22 65)⟩,⟨Z715,Z4442,Z715,Z715⟩,⟨(R u93 Z1581 93),Z5131,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2421 109),Z6138,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3708,(R (R Z7455 u16 16) u80 80),(R u84 Z175 84)⟩,⟨(R (R u84 Z1036 84) u88 88),Z4651,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1830,Z5271,Z1830,Z1830⟩,⟨(R u49 Z2588 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3938,Z7771,(R Z352 u103 103)⟩,⟨(R u93 Z1299 93),Z4848,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u56 Z2044 56),Z5597,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u49 Z2913 49),Z6560,(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨Z511,Z4124,Z511,Z511⟩,⟨(R u124 Z1446 124),Z4993,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u124 (R u108 Z2278 108) 124),Z5742,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z6843,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3505,Z7354,(R u1 Z39 1)⟩,⟨Z776,(R (R Z4481 u39 39) u103 103),Z776,Z776⟩,⟨(R (R Z1653 u80 80) u88 88),Z5156,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2485 u80 80),Z6202,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u65 Z227 65),Z3761,(R (R Z7484 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R u86 Z1131 86),Z4738,(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z1856,Z5306,Z1856,Z1856⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6410,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z386,Z4012,(R Z7811 u64 64),Z386⟩,⟨Z1344,(R (R Z4878 u39 39) u103 103),Z1344,Z1344⟩,⟨(R Z2082 u120 120),Z5624,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u124 Z2987 124),Z6608,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z544,Z4168,Z544,Z544⟩,⟨(R u29 Z1470 29),Z5020,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2303 45),Z5797,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3263,Z6872,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3589,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z71 65)⟩,⟨(R u84 Z923 84),Z4526,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1729,Z5222,Z1729,Z1729⟩,⟨(R u113 Z2518 113),Z6262,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3826,(R Z7662 u88 88),(R u86 Z281 86)⟩,⟨Z1154,Z4767,Z1154,Z1154⟩,⟨(R Z1920 u103 103),Z5527,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u62 (R u56 Z2745 56) 62),(R Z6456 u88 88),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z459,Z4065,Z459,Z459⟩,⟨Z1376,Z4920,Z1376,Z1376⟩,⟨(R Z2159 u44 44),(R (R Z5664 u39 39) u103 103),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z3030 124),(R Z6700 u64 64),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z565,(R (R Z4222 u39 39) u103 103),Z565,Z565⟩,⟨(R u93 Z1493 93),Z5060,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2325 109),Z5990,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3331,(R Z7026 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3639,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u65 Z125 65)⟩,⟨(R u84 Z969 84),(R (R Z4592 u39 39) u103 103),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1785,Z5246,Z1785,Z1785⟩,⟨(R u113 Z2551 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z314,Z3868,Z7736,Z314⟩,⟨(R Z1197 u88 88),(R (R Z4818 u39 39) u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1960,(R (R Z5560 u39 39) u103 103),Z1960,Z1960⟩,⟨(R (R Z2838 u103 103) u120 120),Z6504,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z492,Z4088,Z492,Z492⟩,⟨Z1409,Z4970,Z1409,Z1409⟩,⟨(R u108 Z2219 108),Z5708,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u124 (R u108 Z3088 108) 124),(R (R Z6782 u16 16) u80 80),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4391 u39 39) u103 103),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u93 Z1529 93),Z5108,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2359 109),Z6068,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3393,(R Z7162 u64 64),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3465,(R (R Z7296 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z721 u80 80),Z4450,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1591 93),Z5138,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6156,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨(R u84 Z181 84),Z3718,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u84 Z181 84)⟩,⟨(R (R u84 Z1040 84) u88 88),Z4670,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R Z1840 u44 44),Z5278,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2602 113),Z6350,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z357,Z3976,Z7782,Z357⟩,⟨Z1311,Z4852,Z1311,Z1311⟩,⟨Z2048,Z5602,Z2048,Z2048⟩,⟨(R u113 Z2934 113),Z6570,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z519,Z4142,Z519,Z519⟩,⟨(R u84 Z1450 84),Z4997,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u124 (R u108 Z2282 108) 124),(R (R Z5761 u39 39) u103 103),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6848,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3524,Z7371,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4487,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5160,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2506 113),Z6224,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z244,Z3765,(R (R (R Z7488 u16 16) u64 64) u80 80),Z244⟩,⟨(R u86 Z1141 86),Z4742,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨Z1860,Z5512,Z1860,Z1860⟩,⟨(R u49 Z2682 49),Z6418,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z4020 u39 39) u103 103),(R Z7836 u64 64),(R (R Z403 u80 80) u88 88)⟩,⟨Z1351,Z4897,Z1351,Z1351⟩,⟨(R u109 Z2116 109),(R (R Z5631 u39 39) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2999,Z6620,Z2999,Z2999⟩⟩,⟨⟨Z550,Z4188,Z550,Z550⟩,⟨(R u29 Z1475 29),Z5024,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2313 109),Z5810,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3309 124),(R Z6883 u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,(R (R Z7415 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R u86 Z927 86),Z4535,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1737,Z5226,Z1737,Z1737⟩,⟨(R u49 Z2523 49),Z6280,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u86 Z285 86),Z3843,(R Z7674 u88 88),(R u86 Z285 86)⟩,⟨Z1161,Z4773,Z1161,Z1161⟩,⟨Z1937,Z5535,Z1937,Z1937⟩,⟨(R u86 Z2779 86),(R Z6464 u88 88),(R u86 Z2779 86),(R u86 Z2779 86)⟩⟩,⟨⟨Z470,Z4072,Z470,Z470⟩,⟨Z1382,Z4926,Z1382,Z1382⟩,⟨(R u108 Z2178 108),(R (R Z5672 u39 39) u103 103),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 Z3034 124),(R (R Z6749 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z579,Z4227,Z579,Z579⟩,⟨(R u93 Z1497 93),Z5064,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2330 45),Z6014,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3339,(R (R Z7069 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3645,(R (R Z7438 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z980,Z4603,Z980,Z980⟩,⟨(R Z1812 u103 103),(R (R Z5250 u39 39) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2555 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z328,Z3876,Z7742,Z328⟩,⟨Z1209,Z4826,Z1209,Z1209⟩,⟨Z1966,Z5567,Z1966,Z1966⟩,⟨(R u56 Z2844 56),Z6524,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z498,Z4096,Z498,Z498⟩,⟨Z1413,Z4974,Z1413,Z1413⟩,⟨(R u108 Z2225 108),Z5718,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u124 (R u108 Z3092 108) 124),(R (R Z6787 u16 16) u80 80),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4420,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1553,Z5115,Z1553,Z1553⟩,⟨(R Z2381 u126 126),Z6094,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3410,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3410,Z3410⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3491,(R (R Z7301 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z746 u16 16),Z4467,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1595 93),Z5142,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6178,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R u84 Z186 84),Z3735,(R (R Z7465 u16 16) u80 80),(R u84 Z186 84)⟩,⟨(R u29 Z1057 29),Z4690,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1847,(R (R Z5285 u39 39) u103 103),Z1847,Z1847⟩,⟨(R u113 Z2613 113),Z6362,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z365,Z3984,(R Z7790 u64 64),Z365⟩,⟨Z1323,(R (R Z4860 u39 39) u103 103),Z1323,Z1323⟩,⟨Z2069,(R (R Z5609 u39 39) u103 103),Z2069,Z2069⟩,⟨(R u62 Z2953 62),Z6584,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z529,Z4152,Z529,Z529⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R Z5004 u39 39) u103 103),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u124 (R u108 Z2287 108) 124),Z5773,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨Z3242,(R Z6855 u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3555,(R (R (R Z7399 u16 16) u80 80) u88 88),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4511,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5167 u39 39) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2510 113),Z6244,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z258,Z3773,(R Z7611 u64 64),Z258⟩,⟨(R (R u86 Z1145 86) u88 88),Z4751,(R (R u86 Z1145 86) u88 88),(R (R u86 Z1145 86) u88 88)⟩,⟨Z1867,Z5516,Z1867,Z1867⟩,⟨(R u113 Z2713 113),Z6432,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4032,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1357,Z4909,Z1357,Z1357⟩,⟨Z2133,Z5642,Z2133,Z2133⟩,⟨(R Z3020 u60 60),Z6656,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z556,Z4204,Z556,Z556⟩,⟨(R u93 Z1485 93),(R (R Z5031 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2317 109),(R (R Z5823 u39 39) u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3319,(R (R Z6937 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3617,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u1 Z101 1)⟩,⟨Z954,Z4556,Z954,Z954⟩,⟨Z1755,Z5230,Z1755,Z1755⟩,⟨(R u49 Z2527 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u86 Z289 86),Z3850,(R (R Z7684 u64 64) u88 88),(R u86 Z289 86)⟩,⟨Z1170,Z4777,Z1170,Z1170⟩,⟨Z1946,(R (R Z5543 u39 39) u103 103),Z1946,Z1946⟩,⟨(R u56 Z2794 56),(R Z6478 u88 88),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z476,Z4076,Z476,Z476⟩,⟨Z1389,Z4930,Z1389,Z1389⟩,⟨Z2205,(R (R Z5680 u39 39) u103 103),Z2205,Z2205⟩,⟨Z3044,Z6755,Z3044,Z3044⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4251,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u29 Z1501 29),Z5068,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2334 45),Z6038,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3359,(R (R Z7073 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z159,Z3656,(R (R Z7444 u16 16) u80 80),Z159⟩,⟨(R u84 Z1019 84),(R (R Z4624 u39 39) u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1817 u103 103),Z5259,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2574,(R (R Z6326 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z334,Z3880,(R Z7747 u64 64),Z334⟩,⟨Z1254,(R (R Z4830 u39 39) u103 103),Z1254,Z1254⟩,⟨Z1972,Z5580,Z1972,Z1972⟩,⟨(R u56 Z2852 56),Z6538,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z502,Z4103,Z502,Z502⟩,⟨Z1425,Z4981,Z1425,Z1425⟩,⟨Z2241,(R (R Z5725 u39 39) u103 103),Z2241,Z2241⟩,⟨(R u124 Z3096 124),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4427,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1557 29),(R (R Z5119 u39 39) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2386 45),(R (R Z6110 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3430,(R (R Z7194 u16 16) u80 80),Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3454,(R (R Z7200 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z694 u16 16),(R (R Z4438 u39 39) u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1568 29),Z5128,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2411 109),Z6130,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R Z166 u20 20),Z3675,(R (R Z7451 u16 16) u80 80),(R Z166 u20 20)⟩,⟨(R u84 Z1030 84),(R (R Z4647 u39 39) u103 103),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1824,Z5268,Z1824,Z1824⟩,⟨(R u49 Z2579 49),(R (R Z6337 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z349 u103 103),Z3885,(R Z7765 u64 64),(R Z349 u103 103)⟩,⟨(R u93 Z1287 93),(R (R Z4841 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2030,Z5591,Z2030,Z2030⟩,⟨(R (R u56 Z2865 56) u64 64),Z6554,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z507,Z4120,Z507,Z507⟩,⟨(R u124 Z1443 124),Z4990,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z5733,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6839,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3500,(R (R Z7342 u64 64) u88 88),(R u1 Z36 1)⟩,⟨(R Z772 u80 80),Z4475,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5150,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u108 Z2473 108),Z6194,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R u1 Z206 1),Z3758,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u1 Z206 1)⟩,⟨(R u93 Z1082 93),Z4733,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u108 Z1853 108),Z5297,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2626,(R Z6402 u88 88),Z2626,Z2626⟩⟩,⟨⟨(R Z378 u16 16),Z4005,Z7806,(R Z378 u16 16)⟩,⟨Z1336,Z4875,Z1336,Z1336⟩,⟨(R (R Z2079 u103 103) u120 120),Z5618,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u124 Z2975 124),(R Z6598 u64 64),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z539,(R (R Z4160 u39 39) u103 103),Z539,Z539⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R Z5013 u39 39) u103 103),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u45 Z2299 45),(R (R Z5791 u39 39) u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3259,(R Z6862 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3575,(R (R Z7405 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u86 (R u84 Z920 84) 86),(R (R Z4523 u39 39) u103 103),(R u86 (R u84 Z920 84) 86),(R u86 (R u84 Z920 84) 86)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5178,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2515 113),Z6256,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z275,Z3799,(R (R Z7651 u64 64) u88 88),Z275⟩,⟨Z1151,Z4759,Z1151,Z1151⟩,⟨(R u109 Z1905 109),(R (R Z5524 u39 39) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2734,(R Z6448 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z446 65),Z4052,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1368,Z4914,Z1368,Z1368⟩,⟨Z2156,Z5657,Z2156,Z2156⟩,⟨(R u124 Z3026 124),Z6680,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z561,Z4215,Z561,Z561⟩,⟨(R u93 Z1490 93),Z5046,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2322 109),Z5856,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3326,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3633,(R (R (R Z7428 u16 16) u80 80) u88 88),(R u65 Z116 65)⟩,⟨(R Z960 u20 20),Z4563,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1762,(R (R Z5239 u39 39) u103 103),Z1762,Z1762⟩,⟨(R u49 Z2532 49),(R (R Z6306 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z295,Z3857,(R Z7729 u64 64),Z295⟩,⟨Z1193,Z4815,Z1193,Z1193⟩,⟨Z1953,Z5554,Z1953,Z1953⟩,⟨(R Z2835 u120 120),(R (R Z6490 u64 64) u88 88),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z488,Z4084,Z488,Z488⟩,⟨Z1406,Z4967,Z1406,Z1406⟩,⟨(R Z2213 u44 44),Z5693,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u124 (R u108 Z3084 108) 124),Z6771,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨(R u108 Z601 108),Z4384,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5105,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6062,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3382,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3460,Z7278,(R u65 Z23 65)⟩,⟨(R Z718 u80 80),Z4444,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1582 93),Z5132,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2424 109),Z6140,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3710,(R (R Z7456 u16 16) u80 80),(R u84 Z177 84)⟩,⟨(R (R u84 Z1037 84) u88 88),Z4654,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1831,Z5272,Z1831,Z1831⟩,⟨(R u49 Z2589 49),(R (R Z6344 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z353,Z3954,Z7772,Z353⟩,⟨Z1304,Z4849,Z1304,Z1304⟩,⟨Z2045,Z5599,Z2045,Z2045⟩,⟨(R u113 Z2927 113),Z6564,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z512,Z4134,Z512,Z512⟩,⟨(R u84 Z1447 84),(R (R Z4994 u39 39) u103 103),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u108 Z2279 108),Z5746,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z6844,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3506,Z7356,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4483 u39 39) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1655 u80 80),(R (R Z5157 u39 39) u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2496 49),Z6204,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3762,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z232 65)⟩,⟨(R u86 Z1138 86),Z4739,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z1857,Z5509,Z1857,Z1857⟩,⟨(R u124 Z2668 124),Z6412,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z392,Z4013,(R Z7814 u64 64),Z392⟩,⟨Z1347,(R (R Z4882 u39 39) u103 103),Z1347,Z1347⟩,⟨(R u45 Z2084 45),(R (R Z5625 u39 39) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2988 124),Z6612,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z545,Z4172,Z545,Z545⟩,⟨(R u29 Z1471 29),(R (R Z5021 u39 39) u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2305 45),Z5801,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z3296 124),(R Z6873 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨Z88,Z3591,(R (R (R Z7411 u16 16) u80 80) u88 88),Z88⟩,⟨(R u84 Z924 84),Z4528,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1730,Z5223,Z1730,Z1730⟩,⟨(R u113 Z2519 113),Z6270,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z282,Z3827,(R Z7663 u88 88),Z282⟩,⟨Z1155,Z4770,Z1155,Z1155⟩,⟨Z1924,Z5531,Z1924,Z1924⟩,⟨(R u62 (R u56 Z2748 56) 62),(R Z6458 u88 88),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z460,Z4068,Z460,Z460⟩,⟨Z1378,Z4923,Z1378,Z1378⟩,⟨(R u108 Z2164 108),Z5666,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u124 Z3031 124),Z6704,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z567,(R (R Z4223 u39 39) u103 103),Z567,Z567⟩,⟨(R u93 Z1494 93),Z5061,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2326 109),Z5994,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3333,(R (R Z7038 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,(R (R Z7434 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R u84 Z970 84),Z4595,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1788 u39 39),Z5247,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2552 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z317,Z3873,Z7737,Z317⟩,⟨(R Z1198 u88 88),Z4819,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1961,(R (R Z5561 u39 39) u103 103),Z1961,Z1961⟩,⟨(R Z2839 u103 103),Z6512,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z495,(R (R Z4091 u39 39) u103 103),Z495,Z495⟩,⟨Z1410,(R (R Z4971 u39 39) u103 103),Z1410,Z1410⟩,⟨(R u108 Z2220 108),(R (R Z5709 u39 39) u103 103),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u124 Z3089 124),(R (R Z6783 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4392 u39 39) u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 (R u86 Z1531 86) 93),Z5109,(R u93 (R u86 Z1531 86) 93),(R u93 (R u86 Z1531 86) 93)⟩,⟨(R u109 Z2360 109),Z6070,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3395,(R Z7169 u64 64),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3467,(R (R Z7297 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z722,Z4451,Z722,Z722⟩,⟨(R u93 Z1592 93),Z5139,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6172,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R u84 Z183 84),Z3719,(R (R Z7462 u16 16) u80 80),(R u84 Z183 84)⟩,⟨(R (R u84 Z1041 84) u88 88),Z4671,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R Z1843 u44 44),Z5279,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2604 113),(R Z6354 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z359,Z3978,Z7783,Z359⟩,⟨Z1317,Z4854,Z1317,Z1317⟩,⟨(R u56 Z2049 56),Z5603,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z2942,Z6572,Z2942,Z2942⟩⟩,⟨⟨Z522,Z4144,Z522,Z522⟩,⟨Z1451,Z5001,Z1451,Z1451⟩,⟨(R u124 (R u108 Z2284 108) 124),(R (R Z5762 u39 39) u103 103),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6850,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3536,Z7372,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4492,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1659,Z5164,Z1659,Z1659⟩,⟨(R u113 Z2507 113),Z6228,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z247,Z3767,(R Z7521 u64 64),Z247⟩,⟨(R (R u86 Z1142 86) u88 88),(R (R Z4743 u39 39) u103 103),(R (R u86 Z1142 86) u88 88),(R (R u86 Z1142 86) u88 88)⟩,⟨(R u108 Z1861 108),(R (R Z5513 u39 39) u103 103),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u49 Z2687 49),Z6420,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4022,(R Z7839 u64 64),(R (R Z404 u80 80) u88 88)⟩,⟨Z1354,Z4904,Z1354,Z1354⟩,⟨(R u109 Z2121 109),Z5632,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3011,Z6622,Z3011,Z3011⟩⟩,⟨⟨Z551,Z4200,Z551,Z551⟩,⟨(R u29 Z1477 29),Z5028,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2314 109),(R (R Z5817 u39 39) u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R Z6886 u16 16) u80 80),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3614,(R (R Z7417 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R u86 Z928 86),Z4536,(R u86 Z928 86),(R u86 Z928 86)⟩,⟨Z1749,(R (R Z5227 u39 39) u103 103),Z1749,Z1749⟩,⟨(R u49 Z2524 49),Z6284,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z286,Z3847,(R (R Z7677 u64 64) u88 88),Z286⟩,⟨Z1164,Z4774,Z1164,Z1164⟩,⟨Z1940,Z5536,Z1940,Z1940⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z6470 u88 88),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z471,Z4073,Z471,Z471⟩,⟨Z1383,Z4927,Z1383,Z1383⟩,⟨Z2182,Z5674,Z2182,Z2182⟩,⟨(R u124 Z3035 124),Z6750,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z586 u16 16),Z4231,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1498 93),(R (R Z5065 u39 39) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2331 45),(R Z6028 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3351,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3649,(R (R Z7440 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z988,Z4604,Z988,Z988⟩,⟨(R Z1813 u103 103),Z5252,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2556 113),(R (R Z6318 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z329,Z3877,Z7743,Z329⟩,⟨(R u56 Z1210 56),Z4827,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1968,Z5571,Z1968,Z1968⟩,⟨(R u56 Z2846 56),Z6528,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z499,Z4098,Z499,Z499⟩,⟨Z1414,Z4978,Z1414,Z1414⟩,⟨Z2231,Z5719,Z2231,Z2231⟩,⟨(R u124 Z3093 124),(R (R Z6788 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4422,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1554 29),Z5116,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2382,Z6102,Z2382,Z2382⟩,⟨Z3417,(R (R Z7191 u16 16) u80 80),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3493,(R (R Z7302 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z747 u16 16),Z4468,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1606,Z5143,Z1606,Z1606⟩,⟨(R u108 Z2466 108),Z6180,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R u84 Z187 84),Z3737,(R (R Z7466 u16 16) u80 80),(R u84 Z187 84)⟩,⟨(R Z1065 u22 22),Z4692,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1848,(R (R Z5286 u39 39) u103 103),Z1848,Z1848⟩,⟨(R u113 Z2614 113),Z6366,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z366,Z3993,(R Z7793 u64 64),Z366⟩,⟨Z1327,Z4867,Z1327,Z1327⟩,⟨Z2071,Z5610,Z2071,Z2071⟩,⟨(R u62 Z2963 62),Z6586,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z530,Z4155,Z530,Z530⟩,⟨(R u124 Z1455 124),Z5005,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u124 (R u108 Z2288 108) 124),Z5778,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨Z3244,Z6857,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3559,(R (R Z7400 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z883,Z4512,Z883,Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5171 u39 39) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2511 113),(R Z6246 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z262,Z3774,Z7618,Z262⟩,⟨(R u86 Z1146 86),Z4754,(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z1871,Z5520,Z1871,Z1871⟩,⟨(R u113 Z2719 113),Z6434,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z429,Z4045,Z429,Z429⟩,⟨Z1358,Z4910,Z1358,Z1358⟩,⟨Z2136,Z5646,Z2136,Z2136⟩,⟨(R Z3021 u60 60),Z6658,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z557,Z4207,Z557,Z557⟩,⟨(R u93 Z1486 93),(R (R Z5035 u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2318 109),(R (R Z5827 u39 39) u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3320,(R (R Z6938 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3618,(R (R (R Z7423 u16 16) u80 80) u88 88),(R u1 Z102 1)⟩,⟨Z955,(R (R Z4557 u39 39) u103 103),Z955,Z955⟩,⟨Z1756,Z5234,Z1756,Z1756⟩,⟨(R u49 Z2528 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3852,Z7689,(R u86 Z290 86)⟩,⟨Z1171,Z4779,Z1171,Z1171⟩,⟨Z1947,Z5546,Z1947,Z1947⟩,⟨(R u56 Z2796 56),(R Z6480 u88 88),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z477,Z4078,Z477,Z477⟩,⟨Z1391,Z4931,Z1391,Z1391⟩,⟨Z2209,(R (R Z5681 u39 39) u103 103),Z2209,Z2209⟩,⟨Z3051,Z6758,Z3051,Z3051⟩⟩,⟨⟨Z593,Z4252,Z593,Z593⟩,⟨(R u29 Z1503 29),Z5072,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6042 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3372,(R (R Z7074 u16 16) u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3665,(R (R Z7445 u16 16) u80 80),(R Z162 u20 20)⟩,⟨(R u84 Z1023 84),(R (R Z4627 u39 39) u103 103),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1818,(R (R Z5260 u39 39) u103 103),Z1818,Z1818⟩,⟨Z2575,(R (R Z6328 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z340,Z3881,Z7754,Z340⟩,⟨(R u29 Z1255 29),Z4831,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1973,Z5587,Z1973,Z1973⟩,⟨(R u56 Z2853 56),Z6540,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z503,Z4104,Z503,Z503⟩,⟨(R (R Z1437 u20 20) u60 60),Z4982,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u108 Z2269 108),(R (R Z5726 u39 39) u103 103),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u124 (R u108 Z3097 108) 124),(R (R Z6828 u64 64) u88 88),(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨Z671,Z4428,Z671,Z671⟩,⟨(R u29 Z1564 29),Z5121,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2394 45),Z6114,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3433,(R (R Z7196 u16 16) u80 80),Z3433,Z3433⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36468 ok36468)
