import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s33684 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522847) (lf 57349) (lf 57349)) (node (lf 130304007577771) (lf 12885426206) (lf 130304007577771) (lf 130304007577771)) (node (lf 13758980235) (lf 129752774959212) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803303) (lf 6789068429939049660430) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11476770955) (lf 3359067) (lf 11476770955) (lf 11476770955)) (node (lf 16308936883) (lf 138551351017536) (lf 16308936883) (lf 16308936883)) (node (lf 119311307530389) (lf 108862054252566) (lf 119311307530389) (lf 119311307530389)) (node (lf 16175194287) (lf 7969786154746709934100) (lf 16175194287) (lf 16175194287))) (node (node (lf 5838659603) (lf 1597518) (lf 5838659603) (lf 5838659603)) (node (lf 66524279136309) (lf 1116998268757737502) (lf 66524279136309) (lf 66524279136309)) (node (lf 1117015867454570708) (lf 1071975468972752984) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 136905641205941) (lf 6789149506826970382372) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 88255274414894044026257412) (lf 1135014320561684532) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228309039) (lf 9297978767246163886132) (lf 4228309039) (lf 4228309039)) (node (lf 1013431976714764496) (lf 1062958372838277128) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1121531562716496056) (lf 8781623053369664536624) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1597579) (lf 3359023) (lf 1597579) (lf 1597579)) (node (lf 61026184060943) (lf 11543363628) (lf 61026184060943) (lf 61026184060943)) (node (lf 1062963875027697804) (lf 1107970729612066824) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7449976939) (lf 6125057700878335901710) (lf 7449976939) (lf 7449976939))) (node (node (lf 918820095354028164) (lf 3228009) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 101716973740181) (lf 14227767374) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151126) (lf 1044925283906158628) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7584194609) (lf 8707836061681529323540) (lf 7584194609) (lf 7584194609))) (node (node (lf 5972877321) (lf 819744752848519196) (lf 5972877321) (lf 5972877321)) (node (lf 136902151184565) (lf 1117010363385823262) (lf 136902151184565) (lf 136902151184565)) (node (lf 1827027) (lf 5534662808028219293704) (lf 1827027) (lf 1827027)) (node (lf 16712130803) (lf 9076590807967389319204) (lf 16712130803) (lf 16712130803))) (node (node (lf 11745419399) (lf 1135012670153392192) (lf 11745419399) (lf 11745419399)) (node (lf 12953526449) (lf 8855301946572114755638) (lf 12953526449) (lf 12953526449)) (node (lf 1990891) (lf 9076861008551869251592) (lf 1990891) (lf 1990891)) (node (lf 16510599358) (lf 9076843020541638803512) (lf 16510599358) (lf 16510599358)))) (node (node (node (lf 10000343173) (lf 3391803) (lf 10000343173) (lf 10000343173)) (node (lf 131403384938639) (lf 131953073193006) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192783) (lf 698139315632504846) (lf 62128917192783) (lf 62128917192783)) (node (lf 110016824881924623227781164) (lf 9002803819577788989454) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 95667109314694) (lf 3424633) (lf 95667109314694) (lf 95667109314694)) (node (lf 1499191) (lf 136354475212896) (lf 1499191) (lf 1499191)) (node (lf 8191327264458147414166) (lf 108863463579696) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1085498367919587536) (lf 6789194535126662774806) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10478164980977407000588) (lf 138551552344094) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564851) (lf 8855337969871575646252) (lf 1564851) (lf 1564851)) (node (lf 6241755165) (lf 6789077433839769534472) (lf 6241755165) (lf 6241755165)) (node (lf 8121147509) (lf 8781587017975575740452) (lf 8121147509) (lf 8121147509))) (node (node (lf 12416589989) (lf 1135023667417153620) (lf 12416589989) (lf 12416589989)) (node (lf 1035937878814244998) (lf 9298077853035035983936) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906709733) (lf 7969732107153134878732) (lf 15906709733) (lf 15906709733)) (node (lf 3219847) (lf 1108013064970485864) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355786375) (lf 3539277) (lf 13355786375) (lf 13355786375)) (node (lf 1369155863667154988) (lf 112162400469046) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1080987069898653896) (lf 738675560972320788) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 139104127393965) (lf 7674521155976508391444) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 46732801187861) (lf 13087637548) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669479) (lf 7822338307344378200092) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901717) (lf 1107986673805738040) (lf 8120901717) (lf 8120901717)) (node (lf 68727597867093) (lf 1098987170796830742) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 15101075613) (lf 900815587817930787) (lf 15101075613) (lf 15101075613)) (node (lf 8389107741) (lf 7527172397661583638574) (lf 8389107741) (lf 8389107741)) (node (lf 6376054863) (lf 891809492369801224) (lf 6376054863) (lf 6376054863)) (node (lf 66527500640313) (lf 8781623047872106397734) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1400875) (lf 95667980976156) (lf 1400875) (lf 1400875)) (node (lf 114912455614601) (lf 8855401035659521736776) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 8560117989505461846028) (lf 15638257863) (lf 15638257863)) (node (lf 3244303) (lf 9076861052532334362712) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 9518673074317735018500) (lf 3260709) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 130303739076749) (lf 14227767326) (lf 130303739076749) (lf 130303739076749)) (node (lf 7315529805) (lf 698140414741495816) (lf 7315529805) (lf 7315529805)) (node (lf 15638257865) (lf 9076464695083194810382) (lf 15638257865) (lf 15638257865))) (node (node (lf 1155085) (lf 3539291) (lf 1155085) (lf 1155085)) (node (lf 8929043885775664726162) (lf 117661166649416) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704738771093) (lf 972859991139221526) (lf 134704738771093) (lf 134704738771093)) (node (lf 1974385) (lf 8707691946493453205524) (lf 1974385) (lf 1974385))) (node (node (lf 30238650327059) (lf 14362894422) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362543157) (lf 954873077803057182) (lf 4362543157) (lf 4362543157)) (node (lf 778333) (lf 1071986464089030764) (lf 778333) (lf 778333)) (node (lf 139104664330421) (lf 8560036937906308562980) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12148056197) (lf 963870386754863158) (lf 12148056197) (lf 12148056197)) (node (lf 12953575599) (lf 7822320306140008218676) (lf 12953575599) (lf 12953575599)) (node (lf 827427) (lf 8560226073697495678984) (lf 827427) (lf 827427)) (node (lf 8389566573) (lf 8781713125362212110384) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 1089541) (lf 3211569) (lf 1089541) (lf 1089541)) (node (lf 91276186993368266130636814) (lf 131952938975276) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 61028331806735) (lf 738675560435449868) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943819) (lf 7674584203072756809742) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828892453707908) (lf 3244397) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 134702859493557) (lf 16643981390) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311441748167) (lf 1107975678689460260) (lf 119311441748167) (lf 119311441748167)) (node (lf 62129454063665) (lf 9076843000750429503508) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5973155861) (lf 107213926793246) (lf 5973155861) (lf 5973155861)) (node (lf 516157) (lf 1135043453861691422) (lf 516157) (lf 516157)) (node (lf 1728667) (lf 8707502788712033533960) (lf 1728667) (lf 1728667)) (node (lf 16712130775) (lf 8560118002699601379364) (lf 16712130775) (lf 16712130775))) (node (node (lf 100617059360903) (lf 1008916280780783688) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728707) (lf 8855355989767643299894) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 7969633027961332547596) (lf 1990819) (lf 1990819)) (node (lf 8389599329) (lf 1044949476047650896) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 11074183301) (lf 3375425) (lf 11074183301) (lf 11074183301)) (node (lf 8781442908838841073806) (lf 105565196386356) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 101553901350691461298487368) (lf 747682759824424974) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 139104127639757) (lf 9076626824669780443150) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12013707411) (lf 3375485) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508503) (lf 138555109113976) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798001593970114710) (lf 1062946279485440048) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1085497268139327664) (lf 8560081966206000955414) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10537312397) (lf 900827139401121836) (lf 10537312397) (lf 10537312397)) (node (lf 1466523) (lf 9298077842039919706156) (lf 1466523) (lf 1466523)) (node (lf 16980386013) (lf 8559964864919107715080) (lf 16980386013) (lf 16980386013)) (node (lf 8121147449) (lf 8707836070477622345764) (lf 8121147449) (lf 8121147449))) (node (node (lf 15637880997) (lf 1080987068958376032) (lf 15637880997) (lf 15637880997)) (node (lf 5973352521) (lf 8855401031261475225664) (lf 5973352521) (lf 5973352521)) (node (lf 15906676901) (lf 891803995080015884) (lf 15906676901) (lf 15906676901)) (node (lf 3482023) (lf 8781623070961850581072) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208417415) (lf 3244369) (lf 11208417415) (lf 11208417415)) (node (lf 12953460911) (lf 123157516910646) (lf 12953460911) (lf 12953460911)) (node (lf 16309199059) (lf 108862054236180) (lf 16309199059) (lf 16309199059)) (node (lf 9298240007368015970476) (lf 6789140490831622602772) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 99516339626117) (lf 13087703092) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802505322663) (lf 900815587817930782) (lf 135802505322663) (lf 135802505322663)) (node (lf 103972048137830297584173128) (lf 129755660902508) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 112434676557187077582389332) (lf 8707800033984021921814) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 15033958556) (lf 1080971124630487086) (lf 15033958556) (lf 15033958556)) (node (lf 16980123837) (lf 9298059828740921819182) (lf 16980123837) (lf 16980123837)) (node (lf 1843423) (lf 8707655911099364409352) (lf 1843423) (lf 1843423)) (node (lf 136905775554745) (lf 7969822198936891752496) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 15772000427) (lf 109961632350236) (lf 15772000427) (lf 15772000427)) (node (lf 128107668971721) (lf 1135019264605536332) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911015) (lf 1044943974597197836) (lf 16040911015) (lf 16040911015)) (node (lf 3424537) (lf 9076897092324469669996) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335429) (lf 3211559) (lf 1335429) (lf 1335429)) (node (lf 8707709976289488486540) (lf 16643981342) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114947084) (lf 828747552714588168) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16712016101) (lf 6789077437138304417806) (lf 16712016101) (lf 16712016101))) (node (node (lf 95118293049483) (lf 3440993) (lf 95118293049483) (lf 95118293049483)) (node (lf 64324987412501) (lf 138551887888456) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002018649834406036) (lf 1098963531296833558) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7584211049) (lf 1044943975134068756) (lf 7584211049) (lf 7584211049))) (node (node (lf 117659959222418) (lf 16107724912) (lf 117659959222418) (lf 117659959222418)) (node (lf 11511308769138242404404) (lf 112155421147166) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 778315) (lf 5239505895649074839560) (lf 778315) (lf 778315)) (node (lf 9298276040563618382004) (lf 9076545771971115532324) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 8412526040113556504708) (lf 1080971125167358006) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564847) (lf 954862082686828596) (lf 1564847) (lf 1564847)) (node (lf 1925349) (lf 8560262102494514708488) (lf 1925349) (lf 1925349)) (node (lf 139104597409980) (lf 1044943977549987896) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 73733) (lf 3424565) (lf 73733) (lf 73733)) (node (lf 91277957943850287122137102) (lf 100067235512366) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364644900102929465358) (lf 108862054170636) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941613) (lf 9002749776382260445198) (lf 1941613) (lf 1941613))) (node (node (lf 9961448981879698046982) (lf 3482023) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134702859460773) (lf 131955623329876) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311441649815) (lf 936839992360697894) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507192107185) (lf 6493992586751244533782) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1261056277933621256) (lf 107214597963806) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 516139) (lf 7527082324569524437036) (lf 516139) (lf 516139)) (node (lf 6510321749) (lf 6789068426640514777096) (lf 6510321749) (lf 6510321749)) (node (lf 136905775308983) (lf 972886382169751588) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 11208532105) (lf 1135017070347386952) (lf 11208532105) (lf 11208532105)) (node (lf 1459212463857270788) (lf 8855401025763917086774) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 7852597349) (lf 7674512144379207122956) (lf 7852597349) (lf 7852597349)) (node (lf 8389402689) (lf 1107999870830952528) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 1543577607) (lf 3178821) (lf 1543577607) (lf 1543577607)) (node (lf 1450033) (lf 116560312827956) (lf 1450033) (lf 1450033)) (node (lf 123709085556937) (lf 936833944174329870) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057823949) (lf 7969930266636251168782) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14161436819) (lf 3506557) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 7527082315773431414812) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973401685) (lf 108864000450616) (lf 5973401685) (lf 5973401685)) (node (lf 16443662547) (lf 7674674279463350894614) (lf 16443662547) (lf 16443662547))) (node (node (lf 121506572181645) (lf 107213927071788) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362575917) (lf 9150666019036560490540) (lf 4362575917) (lf 4362575917)) (node (lf 14832803997) (lf 891802895299936264) (lf 14832803997) (lf 14832803997)) (node (lf 8121131113) (lf 9003074047650059616292) (lf 8121131113) (lf 8121131113))) (node (node (lf 15637815433) (lf 1117024659922944112) (lf 15637815433) (lf 15637815433)) (node (lf 5973286921) (lf 9150666030031676768320) (lf 5973286921) (lf 5973286921)) (node (lf 7449944167) (lf 7674638245168773726220) (lf 7449944167) (lf 7449944167)) (node (lf 3211529) (lf 9003074071839315427408) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122313) (lf 3424597) (lf 1122313) (lf 1122313)) (node (lf 16174686381) (lf 109964048269376) (lf 16174686381) (lf 16174686381)) (node (lf 16309182611) (lf 1062934734143586324) (lf 16309182611) (lf 16309182611)) (node (lf 62129856929839) (lf 8560027921910960783380) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 954848892909928580) (lf 13087801408) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651925158) (lf 864791188308672542) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622509769) (lf 972891879123910736) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905641320629) (lf 8707836062781040951318) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 319523) (lf 900818892459933748) (lf 319523) (lf 319523)) (node (lf 12684992669) (lf 954858784151945262) (lf 12684992669) (lf 12684992669)) (node (lf 6510288977) (lf 891813890416377864) (lf 6510288977) (lf 6510288977)) (node (lf 136905641238745) (lf 972886382975057968) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1417261) (lf 117658213859356) (lf 1417261) (lf 1417261)) (node (lf 1044953874766045382) (lf 9298276018015710412876) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1908841) (lf 9002947933666353479692) (lf 1908841) (lf 1908841)) (lf 3473693)))) (node (node (node (node (lf 1335431) (lf 3326247) (lf 1335431) (lf 1335431)) (node (lf 26941189349415) (lf 100067101294636) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510062301325) (lf 1044920334828765192) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175145161) (lf 8559964868217642598414) (lf 16175145161) (lf 16175145161))) (node (node (lf 112710479093893) (lf 3309923) (lf 112710479093893) (lf 112710479093893)) (node (lf 93089501971846011145191444) (lf 123158993305676) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1761367) (lf 828752501791981604) (lf 1761367) (lf 1761367)) (node (lf 62129856716849) (lf 8560226080294565445652) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1543675913) (lf 16913031292) (lf 1543675913) (lf 1543675913)) (node (lf 12953526455) (lf 1135019264605519902) (lf 12953526455) (lf 12953526455)) (node (lf 1827037) (lf 7969624018563054534664) (lf 1827037) (lf 1827037)) (node (lf 2023543) (lf 7969786163542802956324) (lf 2023543) (lf 2023543))) (node (node (lf 10847144907794593103878) (lf 1080969474624847936) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12953575609) (lf 7379562420672666271798) (lf 12953575609) (lf 12953575609)) (node (lf 1925351) (lf 8707908112678497615880) (lf 1925351) (lf 1925351)) (node (lf 16577847519) (lf 8707800052675719594040) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 2483200005) (lf 3424567) (lf 2483200005) (lf 2483200005)) (node (lf 131403519221927) (lf 11677581358) (lf 131403519221927) (lf 131403519221927)) (node (lf 53331750412365) (lf 1062934733606715404) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722466349) (lf 9002758783581515202574) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9597698182) (lf 3211639) (lf 9597698182) (lf 9597698182)) (node (lf 9002857885867424759956) (lf 131955757547606) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653068487) (lf 1071947981182058534) (lf 135804653068487) (lf 135804653068487)) (node (lf 132507057856721) (lf 8560027923010472411158) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1286299) (lf 117660831105054) (lf 1286299) (lf 1286299)) (node (lf 1564861) (lf 9150404810258172526636) (lf 1564861) (lf 1564861)) (node (lf 6241820749) (lf 8559955857719852957704) (lf 6241820749) (lf 6241820749)) (node (lf 16577781943) (lf 1107994370991112228) (lf 16577781943) (lf 16577781943))) (node (node (lf 15637815463) (lf 136352529055822) (lf 15637815463) (lf 15637815463)) (node (lf 118210990497927) (lf 9298276005921082507318) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315693605) (lf 6493992581253686394892) (lf 7315693605) (lf 7315693605)) (node (lf 7584096321) (lf 1098997069622706264) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 2617434119) (lf 3342661) (lf 2617434119) (lf 2617434119)) (node (lf 62126769446957) (lf 136351522422836) (lf 62126769446957) (lf 62126769446957)) (node (lf 123159329734856) (lf 1071941932995690510) (lf 123159329734856) (lf 123159329734856)) (node (lf 132507057627309) (lf 9003056021156922195982) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 29139004465171) (lf 10940022812) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802102669491) (lf 8855301932278463594524) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120901719) (lf 1044936279022436408) (lf 8120901719) (lf 8120901719)) (node (lf 16309182643) (lf 936857584211197974) (lf 16309182643) (lf 16309182643))) (node (node (lf 10551960965571011592206) (lf 1116987276527599660) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4094074909) (lf 9297978763947629002798) (lf 4094074909) (lf 4094074909)) (node (lf 1826911) (lf 6494001586253917896712) (lf 1826911) (lf 1826911)) (node (lf 66528305946681) (lf 972886382303969318) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1044931881714614408) (lf 1135043456478969976) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 57729796874249) (lf 8855355999663247949896) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927719) (lf 9002803818478277361676) (lf 7449927719) (lf 7449927719)) (node (lf 3195149) (lf 9003056061838852423768) (lf 3195149) (lf 3195149)))) (node (node (node (lf 109960357789828) (lf 3408215) (lf 109960357789828) (lf 109960357789828)) (node (lf 1466419) (lf 117660629778496) (lf 1466419) (lf 1466419)) (node (lf 5973385237) (lf 738675561106538518) (lf 5973385237) (lf 5973385237)) (node (lf 16175194347) (lf 7674593213570546450452) (lf 16175194347) (lf 16175194347))) (node (node (lf 954862087519248516) (lf 13690830883) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9076653868811560468630) (lf 1080963973643681822) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904298930389) (lf 1098992668690514000) (lf 136904298930389) (lf 136904298930389)) (node (lf 139104933028069) (lf 9076843001849941131286) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1466531) (lf 1080962877555081268) (lf 1466531) (lf 1466531)) (node (lf 1564735) (lf 9150666020136072118318) (lf 1564735) (lf 1564735)) (node (lf 123709890961617) (lf 9076626821371245559816) (lf 123709890961617) (lf 123709890961617)) (node (lf 1121531563521933528) (lf 8560226095687728234544) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 59926403915789) (lf 11543085086) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044953874766045320) (lf 9298240000213807661152) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 13282160193960349040712) (lf 9003074034455920082956) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3408159))))) (node (node (node (node (node (lf 90117) (lf 3178789) (lf 90117) (lf 90117)) (node (lf 130303739125901) (lf 13422362654) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772246155) (lf 698134917183275016) (lf 15772246155) (lf 15772246155)) (node (lf 16175145191) (lf 7969660050658608447502) (lf 16175145191) (lf 16175145191))) (node (node (lf 13624254603) (lf 3391835) (lf 13624254603) (lf 13624254603)) (node (lf 12282388627) (lf 112163608428616) (lf 12282388627) (lf 12282388627)) (node (lf 134704470319253) (lf 936833944711200790) (lf 134704470319253) (lf 134704470319253)) (node (lf 16040943791) (lf 9002803822876323872788) (lf 16040943791) (lf 16040943791))) (node (node (lf 3691241495) (lf 14228414548) (lf 3691241495) (lf 3691241495)) (node (lf 4362543159) (lf 1135012667535654942) (lf 4362543159) (lf 4362543159)) (node (lf 1117012018962530504) (lf 1062977065811017832) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 136905641074869) (lf 891803996690628644) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12148121765) (lf 878307492667850806) (lf 12148121765) (lf 12148121765)) (node (lf 4228309023) (lf 9150449850652492824628) (lf 4228309023) (lf 4228309023)) (node (lf 843877) (lf 1098987169857306632) (lf 843877) (lf 843877)) (node (lf 1121530463204868280) (lf 9002983982254581809200) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1335443) (lf 3457327) (lf 1335443) (lf 1335443)) (node (lf 25841409253391) (lf 116559775957036) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854109071898132620) (lf 698136016963354636) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040960235) (lf 6493992582353198022670) (lf 16040960235) (lf 16040960235))) (node (node (lf 918828891447050372) (lf 3260777) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702591025331) (lf 14362001486) (lf 134702591025331) (lf 134702591025331)) (node (lf 12618104419557713788950) (lf 1062939682415673380) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 62129722499121) (lf 9002983966861419020308) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5973155863) (lf 954852741669879836) (lf 5973155863) (lf 5973155863)) (node (lf 16711622837) (lf 1135024762163740702) (lf 16711622837) (lf 16711622837)) (node (lf 1827019) (lf 6493893499862860808200) (lf 1827019) (lf 1827019)) (node (lf 136905775538391) (lf 891813892295426084) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 15503581351) (lf 1135014321366990912) (lf 15503581351) (lf 15503581351)) (node (lf 869299194305118384) (lf 9150449851752004452406) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925315) (lf 9076870015751124008968) (lf 1925315) (lf 1925315)) (node (lf 15973728446) (lf 9003074058645175894072) (lf 15973728446) (lf 15973728446)))) (node (node (node (lf 11074084997) (lf 3473723) (lf 11074084997) (lf 11074084997)) (node (lf 131404458745999) (lf 136351119769646) (lf 131404458745999) (lf 131404458745999)) (node (lf 53331750395977) (lf 698140415144149006) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091627) (lf 7969822180245194080270) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1204243) (lf 3449251) (lf 1204243) (lf 1204243)) (node (lf 31339772796967) (lf 138553498501216) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061571222) (lf 936845489918836784) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1085498367919587504) (lf 891809493309325334) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10478164998020038606868) (lf 783720904101576748) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564843) (lf 9298059827641410191404) (lf 1564843) (lf 1564843)) (node (lf 8389369885) (lf 891795198718427144) (lf 8389369885) (lf 8389369885)) (node (lf 66528440393817) (lf 9002947946860493013028) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 11879620745) (lf 1008923977362178134) (lf 11879620745) (lf 11879620745)) (node (lf 8486466154191170060422) (lf 1080969471202017344) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443580645) (lf 8560027917512914272268) (lf 16443580645) (lf 16443580645)) (node (lf 3293443) (lf 1108015263993741420) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134610055) (lf 3408207) (lf 10134610055) (lf 10134610055)) (node (lf 11879702701) (lf 12214452278) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 747682760227078164) (lf 1728595) (lf 1728595)) (node (lf 9298240007368016167116) (lf 7969669061156398088212) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 83418980840616371454885892) (lf 11678277678) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 135802102669463) (lf 9150666010240467468316) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510288969) (lf 114362498113616) (lf 6510288969) (lf 6510288969)) (node (lf 68727597867061) (lf 1107994370051588118) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1573020) (lf 900815593925050414) (lf 1573020) (lf 1573020)) (node (lf 12953559221) (lf 900815588220796974) (lf 12953559221) (lf 12953559221)) (node (lf 6376054815) (lf 7674638242969750470664) (lf 6376054815) (lf 6376054815)) (node (lf 113643491687329514818043960) (lf 9076861025044543668262) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 3154485291) (lf 98966515908636) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906183) (lf 9298122893429356281928) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257831) (lf 8707691942095406694412) (lf 15638257831) (lf 15638257831)) (node (lf 3277077) (lf 8781713156148537688168) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1106053) (lf 3309861) (lf 1106053) (lf 1106053)) (node (lf 6936768500368374268044) (lf 14362001438) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436448781) (lf 738675560167014408) (lf 5436448781) (lf 5436448781)) (node (lf 136905372803301) (lf 6051207674188580175886) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 42334217805837) (lf 3318163) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 123158724870216) (lf 1482805) (lf 1482805)) (node (lf 134705007206549) (lf 1044920335768289302) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129856946281) (lf 9002839851673342902292) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 47832447049751) (lf 15033720928) (lf 47832447049751) (lf 47832447049751)) (node (lf 66524816023605) (lf 963880277192015902) (lf 66524816023605) (lf 66524816023605)) (node (lf 761939) (lf 1108015261108060268) (lf 761939) (lf 761939)) (node (lf 134705544077493) (lf 8707610890496253411364) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 15369412773) (lf 963877534855512118) (lf 15369412773) (lf 15369412773)) (node (lf 1581247) (lf 7822338320538517733428) (lf 1581247) (lf 1581247)) (node (lf 942115) (lf 8707800026287440527368) (lf 942115) (lf 942115)) (node (lf 114852565098911132447113276) (lf 9076861030542101807152) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 872488965) (lf 3244337) (lf 872488965) (lf 872488965)) (node (lf 91277957943850287122169894) (lf 136350985551916) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12322920488879407095882) (lf 747682759690207244) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 16040943787) (lf 7969732108252646506510) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 3162479) (lf 1171471) (lf 1171471)) (node (lf 101716973625493) (lf 16912449614) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415315) (lf 792724804284579878) (lf 135804250415315) (lf 135804250415315)) (node (lf 7583965233) (lf 9003074038853966594068) (lf 7583965233) (lf 7583965233))) (node (node (lf 5973155849) (lf 98966985670686) (lf 5973155849) (lf 5973155849)) (node (lf 499763) (lf 6715398563727063498796) (lf 499763) (lf 499763)) (node (lf 1663131) (lf 9076437670186895654920) (lf 1663131) (lf 1663131)) (node (lf 16712130743) (lf 9002839860469435924516) (lf 16712130743) (lf 16712130743))) (node (node (lf 8486322024707295297670) (lf 1080973872671359048) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5704884297) (lf 9298077847537477845046) (lf 5704884297) (lf 5704884297)) (node (lf 8929278100447367282850) (lf 8707502790911056789516) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8389599297) (lf 1062963874557165648) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 738671712145571973) (lf 3408193) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 8781505959783715651726) (lf 109963242962996) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12396716465226540220488) (lf 792718756098211854) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 139104127639725) (lf 936857583674327054) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14161191059) (lf 3391869) (lf 14161191059) (lf 14161191059)) (node (lf 30239992635415) (lf 85767141703708) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 1071953478740197424) (lf 1777753) (lf 1777753)) (node (lf 1990771) (lf 8707655918795945803798) (lf 1990771) (lf 1990771))) (node (node (lf 14832345237) (lf 918828892922937388) (lf 14832345237) (lf 14832345237)) (node (lf 1400987) (lf 8855392013067104190508) (lf 1400987) (lf 1400987)) (node (lf 15101304989) (lf 8707538817509052563464) (lf 15101304989) (lf 15101304989)) (node (lf 66528440295513) (lf 8781695104366632828964) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 15637717129) (lf 1117015863829921888) (lf 15637717129) (lf 15637717129)) (node (lf 7047094345) (lf 8855446067257749012544) (lf 7047094345) (lf 7047094345)) (node (lf 16443547813) (lf 8707610877302113878028) (lf 16443547813) (lf 16443547813)) (node (lf 3514795) (lf 9002983999846767853648) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355901063) (lf 3293521) (lf 13355901063) (lf 13355901063)) (node (lf 16174686383) (lf 131953610063926) (lf 16174686383) (lf 16174686383)) (node (lf 14295916691) (lf 936833944576983060) (lf 14295916691) (lf 14295916691)) (node (lf 9298226494919463764140) (lf 891802896105242644) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117110136348821) (lf 12215148598) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802505322647) (lf 95662746484766) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709622509781) (lf 130855172530286) (lf 123709622509781) (lf 123709622509781)) (node (lf 112434528969722038816768052) (lf 9002947939163911618582) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1835200) (lf 1116999921649516590) (lf 1835200) (lf 1835200)) (node (lf 12685058221) (lf 8855355985369596788782) (lf 12685058221) (lf 12685058221)) (node (lf 1827031) (lf 8781442887394336833544) (lf 1827031) (lf 1827031)) (node (lf 136905775456473) (lf 8560118009296671146032) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 11745452171) (lf 112160655638556) (lf 11745452171) (lf 11745452171)) (node (lf 119311039013001) (lf 8855392030659290234956) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577781959) (lf 1062958373106712588) (lf 16577781959) (lf 16577781959)) (lf 3375389)))) (node (node (node (node (lf 1597573) (lf 3227943) (lf 1597573) (lf 1597573)) (node (lf 8707709974640019669132) (lf 16912449566) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323595) (lf 108862054137864) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638241481) (lf 891795199121080334) (lf 15638241481) (lf 15638241481))) (node (node (lf 112710479093899) (lf 3490145) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339638464533) (lf 13690847308) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098997070630109332) (lf 1107970730551590934) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 62129856913489) (lf 1098987170662613012) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 963870385950048390) (lf 16644333688) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115288719541) (lf 963882476215304222) (lf 106115288719541) (lf 106115288719541)) (node (lf 1007711) (lf 6124949611188743929864) (lf 1007711) (lf 1007711)) (node (lf 9150688575524852891828) (lf 6789194542823244169252) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1368103) (lf 1135007172595253302) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 9150666023434607001652) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 8707836055084459556872) (lf 1990885) (lf 1990885)) (node (lf 139104597278908) (lf 1098987173078532152) (lf 139104597278908) (lf 139104597278908)))) (node (node (node (lf 1409392645) (lf 3506485) (lf 1409392645) (lf 1409392645)) (node (lf 97318524510375) (lf 105564793733166) (lf 97318524510375) (lf 97318524510375)) (node (lf 12322920488879407095822) (lf 936833944040112140) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 68726792478797) (lf 9076536752677232869390) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9961593105863866925062) (lf 3195253) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 134702322458773) (lf 136353669906516) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415255) (lf 972868789379727398) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507192074449) (lf 6789140491931134230550) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1269787) (lf 109964249595934) (lf 1269787) (lf 1269787)) (node (lf 417835) (lf 7822230229749414133804) (lf 417835) (lf 417835)) (node (lf 6510321741) (lf 891794099206782984) (lf 6510321741) (lf 6510321741)) (node (lf 16577880279) (lf 1044943976207810596) (lf 16577880279) (lf 16577880279))) (node (node (lf 15637733541) (lf 1080976073842098252) (lf 15637733541) (lf 15637733541)) (node (lf 1459221259950292996) (lf 9150548930943806783542) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 860261) (lf 8707529812508821061644) (lf 860261) (lf 860261)) (node (lf 8121098337) (lf 1044953874094162008) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 2617319431) (lf 3195205) (lf 2617319431) (lf 2617319431)) (node (lf 35737416622125) (lf 117659824472116) (lf 35737416622125) (lf 35737416622125)) (node (lf 132505178579145) (lf 972862741193359374) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057823917) (lf 8560262105793049591822) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7748434236364146507923) (lf 3539325) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104703966975552176150) (lf 810733700068573212) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510288983) (lf 936849887965347896) (lf 6510288983) (lf 6510288983)) (node (lf 16443662515) (lf 7969822184643240591382) (lf 16443662515) (lf 16443662515))) (node (node (lf 8117414155484147122316) (lf 1008900885470511148) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362575901) (lf 7084369475098456277038) (lf 4362575901) (lf 4362575901)) (node (lf 16980353229) (lf 7674584199774221926408) (lf 16980353229) (lf 16980353229)) (node (lf 8121131097) (lf 9076861023945032040484) (lf 8121131097) (lf 8121131097))) (node (node (lf 15637880969) (lf 1117024662070427760) (lf 15637880969) (lf 15637880969)) (node (lf 7047028745) (lf 9298239982621621616704) (lf 7047028745) (lf 7047028745)) (node (lf 7986815079) (lf 7969786150348663422988) (lf 7986815079) (lf 7986815079)) (node (lf 3227913) (lf 9076861048134287851600) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1188989884648439812) (lf 3490133) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 132504104607917) (lf 112163071557696) (lf 132504104607917) (lf 132504104607917)) (node (lf 8929188018558074372242) (lf 1071941933398343700) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856700463) (lf 8707601874500905631764) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 954862087519248530) (lf 13422362659) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9076653869361651925142) (lf 918834384642424862) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136904298930391) (lf 1044949473161969744) (lf 136904298930391) (lf 136904298930391)) (node (lf 139104664576213) (lf 9002983967960930648086) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1351843) (lf 900827139937992756) (lf 1351843) (lf 1351843)) (node (lf 16980091053) (lf 963865983540903982) (lf 16980091053) (lf 16980091053)) (node (lf 12986944728738600517712) (lf 7674674271766769500168) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 136905641238713) (lf 1044943977013116976) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 26941055082509) (lf 131951865233436) (lf 26941055082509) (lf 26941055082509)) (node (lf 972891882211819656) (lf 1135023662652096590) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 66528037642313) (lf 8560262104693537964044) (lf 66528037642313) (lf 66528037642313)) (lf 3490077)))) (node (node (node (node (lf 1597575) (lf 3375405) (lf 1597575) (lf 1597575)) (node (lf 26941189349391) (lf 105564659515436) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306155323533) (lf 1062934733338279944) (lf 130306155323533) (lf 130306155323533)) (node (lf 16712016073) (lf 8707538820807587446798) (lf 16712016073) (lf 16712016073))) (node (node (lf 112711552835717) (lf 3342691) (lf 112711552835717) (lf 112711552835717)) (node (lf 93091568025198314593337364) (lf 131955086458956) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254355) (lf 108862658273316) (lf 65426915254355) (lf 65426915254355)) (node (lf 7584194665) (lf 8707800032884510294036) (lf 7584194665) (lf 7584194665))) (node (node (lf 3825393685) (lf 774708756574732316) (lf 3825393685) (lf 3825393685)) (node (lf 136902151184567) (lf 117653516173342) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810643) (lf 8559919828922833928200) (lf 1810643) (lf 1810643)) (node (lf 66528440148023) (lf 8560081973902582349860) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10847144912192639614982) (lf 1080971125838446656) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12953575601) (lf 7527136373262611120182) (lf 12953575601) (lf 12953575601)) (node (lf 1990887) (lf 9076842994153359736840) (lf 1990887) (lf 1990887)) (node (lf 16577847487) (lf 9002947957855609290808) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 172037) (lf 3506487) (lf 172037) (lf 172037)) (node (lf 131403519221903) (lf 116559910174766) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843434573) (lf 1071941932861472780) (lf 62127843434573) (lf 62127843434573)) (node (lf 68726792233005) (lf 9076545759876487626766) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95667109314694) (lf 3252619) (lf 95667109314694) (lf 95667109314694)) (node (lf 9002839869819446395028) (lf 136353804124246) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976533143) (lf 1098969578946330662) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507057856689) (lf 9076536757075279380502) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1269907) (lf 123158389325854) (lf 1269907) (lf 1269907)) (node (lf 1548467) (lf 9150449846254446313516) (lf 1548467) (lf 1548467)) (node (lf 8389369941) (lf 8707529810309797806088) (lf 8389369941) (lf 8389369941)) (node (lf 16577650871) (lf 7969930278730879074340) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416508041) (lf 138551552344142) (lf 12416508041) (lf 12416508041)) (node (lf 127008023044231) (lf 918839882334961728) (lf 127008023044231) (lf 127008023044231)) (node (lf 958565) (lf 6789140486433576091660) (lf 958565) (lf 958565)) (node (lf 1729448235124916288) (lf 1108004268877463640) (lf 1729448235124916288) (lf 1729448235124916288)))) (node (node (node (lf 9597689991) (lf 3391821) (lf 9597689991) (lf 9597689991)) (node (lf 1369129474381430828) (lf 138550545711156) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 131955422757064) (lf 1098963530759962638) (lf 131955422757064) (lf 131955422757064)) (node (lf 139104127590605) (lf 9076861011850404134926) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3557007381) (lf 13087506460) (lf 3557007381) (lf 3557007381)) (node (lf 105015777091735) (lf 9150449837458353291292) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769429) (lf 1062950677531951160) (lf 66526963769429) (lf 66526963769429)) (node (lf 1108019665060905138) (lf 972886381230227478) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 10551960982613777399830) (lf 1116999921515298860) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389107765) (lf 8855301942174068244526) (lf 8389107765) (lf 8389107765)) (node (lf 6510338135) (lf 8707610875103090622472) (lf 6510338135) (lf 6510338135)) (node (lf 8121032793) (lf 1044943976342028326) (lf 8121032793) (lf 8121032793))) (node (node (lf 1044936279761125512) (lf 1135043458626453624) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57730333745161) (lf 1080973869248528456) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798631) (lf 891813890684813324) (lf 7986798631) (lf 7986798631)) (node (lf 3244301) (lf 9076843038133824847960) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1138699) (lf 3424599) (lf 1138699) (lf 1138699)) (node (lf 3691421747) (lf 123158187999296) (lf 3691421747) (lf 3691421747)) (node (lf 7852433429) (lf 747682760361295894) (lf 7852433429) (lf 7852433429)) (node (lf 132507192090799) (lf 9002758786880050085908) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1237015) (lf 13691543628) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 1116992771199516702) (lf 1515577) (lf 1515577)) (node (lf 136903762026697) (lf 1107999867945271376) (lf 136903762026697) (lf 136903762026697)) (node (lf 139104933028053) (lf 9003074039953478221846) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1351717) (lf 1080971125033140276) (lf 1351717) (lf 1351717)) (node (lf 4362592311) (lf 9298276001523035996206) (lf 4362592311) (lf 4362592311)) (node (lf 15101305049) (lf 936857583271673864) (lf 15101305049) (lf 15101305049)) (node (lf 1121531563521933496) (lf 8707800048277673082928) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 90673421238059478307651620) (lf 11677319198) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663051) (lf 9298276029010826690656) (lf 1663051) (lf 1663051)) (node (lf 13282196222757368004680) (lf 9076861010750892507148) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3440927))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 155653) (lf 155653)) (node (lf 130304007577741) (lf 13690830878) (lf 130304007577741) (lf 130304007577741)) (node (lf 1053954476615417994) (lf 698136016694919176) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 136904835915977) (lf 8559955861018387841038) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13624500363) (lf 3440987) (lf 13624500363) (lf 13624500363)) (node (lf 16308953267) (lf 13422411848) (lf 16308953267) (lf 16308953267)) (node (lf 134705007239381) (lf 972859988789911574) (lf 134705007239381) (lf 134705007239381)) (node (lf 16040911023) (lf 7674674278363839266836) (lf 16040911023) (lf 16040911023))) (node (node (lf 5838725143) (lf 14228676692) (lf 5838725143) (lf 5838725143)) (node (lf 66524816023607) (lf 918844280247222302) (lf 66524816023607) (lf 66524816023607)) (node (lf 1117015867454570696) (lf 1071984265065775208) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 139104664461525) (lf 7674593222366639472676) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11611185285) (lf 900819991971561526) (lf 11611185285) (lf 11611185285)) (node (lf 4228243487) (lf 9298023803242437673012) (lf 4228243487) (lf 4228243487)) (node (lf 876645) (lf 1107994369112064008) (lf 876645) (lf 876645)) (node (lf 1024123) (lf 8707908134668730171440) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1597587) (lf 3506479) (lf 1597587) (lf 1597587)) (node (lf 34637770711055) (lf 117659287601196) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062970472097464460) (lf 698139315498287116) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15906726091) (lf 6789140487533087719438) (lf 15906726091) (lf 15906726091))) (node (node (lf 918828892453707914) (lf 3309929) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134702322573461) (lf 15033172046) (lf 134702322573461) (lf 134702322573461)) (node (lf 12618104422856315822102) (lf 1071946881670430756) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 7584161873) (lf 8707908119275567382548) (lf 7584161873) (lf 7584161873))) (node (node (lf 3825377289) (lf 1080953531236483100) (lf 3825377289) (lf 3825377289)) (node (lf 16711688377) (lf 1117024657037197342) (lf 16711688377) (lf 16711688377)) (node (lf 1826971) (lf 891790800671850504) (lf 1826971) (lf 1826971)) (node (lf 136905775538359) (lf 7674674287159932289060) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 12282290311) (lf 918844288233209928) (lf 12282290311) (lf 12282290311)) (node (lf 1630403) (lf 9298023804341949300790) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 6051171644292049518604) (lf 1925283) (lf 1925283)) (node (lf 135255903944894) (lf 9076861034940148318264) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 10000375941) (lf 3506491) (lf 10000375941) (lf 10000375941)) (node (lf 7010555477762724118670) (lf 138550143057966) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843418185) (lf 675618017685717006) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057873101) (lf 8560117990604973473806) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1543675923) (lf 3187075) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 136355548954736) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076770979996205891734) (lf 972874286937866288) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1085498367919390896) (lf 7674638250666331865110) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10478164998020038606860) (lf 878297596391964716) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564827) (lf 7822338316140471222316) (lf 1564827) (lf 1564827)) (node (lf 15101305045) (lf 7674521149379438624776) (lf 15101305045) (lf 15101305045)) (node (lf 8121147497) (lf 9076734923155465437220) (lf 8121147497) (lf 8121147497))) (node (node (lf 15637815461) (lf 1080981571400237142) (lf 15637815461) (lf 15637815461)) (node (lf 1035945575395639430) (lf 1116998268757852224) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241445) (lf 9002749775282748817420) (lf 15638241445) (lf 15638241445)) (node (lf 3350935) (lf 8560262142076933308496) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3457359) (lf 11208351879) (lf 11208351879)) (node (lf 106114751783085) (lf 116560447045686) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839167571) (lf 792718756500865044) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007368016167084) (lf 6125057704176870785044) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 99516339626131) (lf 13087653934) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968418983) (lf 900814488306286622) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120967257) (lf 118760544624728) (lf 8120967257) (lf 8120967257)) (node (lf 66528305913909) (lf 7969930271034297679894) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1835164) (lf 918829992434565166) (lf 1835164) (lf 1835164)) (node (lf 12953559213) (lf 7896107279136445759534) (lf 12953559213) (lf 12953559213)) (node (lf 6375989279) (lf 7969786148149640167432) (lf 6375989279) (lf 6375989279)) (node (lf 136905775554793) (lf 891813893100732464) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11745468587) (lf 100066027552796) (lf 11745468587) (lf 11745468587)) (node (lf 119310502125705) (lf 9298239987019668127816) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577847527) (lf 936857583540109324) (lf 16577847527) (lf 16577847527)) (node (lf 3375385) (lf 9076861061328427384936) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1138821) (lf 3326245) (lf 1138821) (lf 1138821)) (node (lf 8707709976289488486564) (lf 15033171998) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928820162573) (lf 747682759421771784) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175145189) (lf 6124994650483552600078) (lf 16175145189) (lf 16175145189))) (node (node (lf 9887797112474035109892) (lf 3375457) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 31339638579221) (lf 131954818023496) (lf 31339638579221) (lf 31339638579221)) (node (lf 1098999269854716114) (lf 1062934734277804054) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 7584211053) (lf 936857584076980244) (lf 7584211053) (lf 7584211053))) (node (node (lf 100065692762246) (lf 15033983072) (lf 100065692762246) (lf 100065692762246)) (node (lf 8120639541) (lf 1080973869248479262) (lf 8120639541) (lf 8120639541)) (node (lf 761931) (lf 1099009161364930670) (lf 761931) (lf 761931)) (node (lf 9298276040563618513108) (lf 8781397866791225835556) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 99517413499013) (lf 1008913531129298998) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292335) (lf 8855355988668131672116) (lf 12819292335) (lf 12819292335)) (node (lf 13060808272824844976162) (lf 9002947931467330224136) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 139104664527037) (lf 936857586492899384) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1409359877) (lf 3375413) (lf 1409359877) (lf 1409359877)) (node (lf 91277957880799342247591950) (lf 138550008840236) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12322848423588720623630) (lf 792718755963994124) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 15772246187) (lf 8560027918612425900046) (lf 15772246187) (lf 15772246187))) (node (node (lf 43432789794827) (lf 3244399) (lf 43432789794827) (lf 43432789794827)) (node (lf 134702591025317) (lf 117661971955796) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881991) (lf 828753601303609382) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507192107241) (lf 9076861015148939018260) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1261056277933637652) (lf 107214463729694) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 499755) (lf 7822203208151649861676) (lf 499755) (lf 499755)) (node (lf 999920077649821850) (lf 5534689829625983565832) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 136905775440087) (lf 9076626836764408348708) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 11879637157) (lf 1080973874818842696) (lf 11879637157) (lf 11879637157)) (node (lf 6778691657) (lf 963870381587415094) (lf 6778691657) (lf 6778691657)) (node (lf 1876069) (lf 6051198665889813790732) (lf 1876069) (lf 1876069)) (node (lf 8389533793) (lf 1071971073811923024) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 1105927) (lf 3440961) (lf 1105927) (lf 1105927)) (node (lf 8781505959783715618958) (lf 112162266251316) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12396716473473078771784) (lf 828747553117241358) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 130307900154029) (lf 972886380693356558) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12013723795) (lf 3416479) (lf 12013723795) (lf 12013723795)) (node (lf 65424633159703) (lf 7527046286976412385308) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348821) (lf 1098975076504469552) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986913395) (lf 8781442895090918227990) (lf 7986913395) (lf 7986913395))) (node (node (lf 12684861581) (lf 918841537910636588) (lf 12684861581) (lf 12684861581)) (node (lf 855787295240175770) (lf 9150539918246993887276) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 14832804045) (lf 9076473698983914684424) (lf 14832804045) (lf 14832804045)) (node (lf 66528440295481) (lf 9003056033251550101540) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12416589961) (lf 1117015865977405536) (lf 12416589961) (lf 12416589961)) (node (lf 5436416009) (lf 9150593972437638709312) (lf 5436416009) (lf 5436416009)) (node (lf 1099008067021611172) (lf 6789194529629104635916) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3383707) (lf 9076770976141740277840) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13356032135) (lf 3375445) (lf 13356032135) (lf 13356032135)) (node (lf 132504104607919) (lf 136351656640566) (lf 132504104607919) (lf 132504104607919)) (node (lf 16309215443) (lf 972862741596012564) (lf 16309215443) (lf 16309215443)) (node (lf 9298240007367613317292) (lf 7674584206371291693076) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 117110136283269) (lf 13087719478) (lf 117110136283269) (lf 117110136283269)) (node (lf 135801968320663) (lf 1135002771930857502) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441764553) (lf 134153707413620) (lf 119311441764553) (lf 119311441764553)) (node (lf 139104933028083) (lf 9076734915458884042774) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 15033958556) (lf 1135014320159031342) (lf 15033958556) (lf 15033958556)) (node (lf 12685058205) (lf 9150503890549486485550) (lf 12685058205) (lf 12685058205)) (node (lf 1843297) (lf 9002803816279254106120) (lf 1843297) (lf 1843297)) (node (lf 136905775456441) (lf 8707691961886615994416) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15772016811) (lf 10469621788) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035209) (lf 9150666036628746534988) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 7969930265536739541004) (lf 16577781927) (lf 16577781927)) (lf 3391773)))) (node (node (node (node (lf 1138823) (lf 3260711) (lf 1138823) (lf 1138823)) (node (lf 8707709976289488437388) (lf 95669054717996) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082829) (lf 936833943771676680) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803273) (lf 7674521152677973508110) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 112711552835723) (lf 3514795) (lf 112711552835723) (lf 112711552835723)) (node (lf 64325255864357) (lf 116561923440716) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269653364884) (lf 747687708499165220) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 62129856913457) (lf 1107994369917370388) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117659959222406) (lf 16644595832) (lf 117659959222406) (lf 117659959222406)) (node (lf 12416639157) (lf 1080976068271767582) (lf 12416639157) (lf 12416639157)) (node (lf 680011) (lf 6493884492663606050824) (lf 680011) (lf 680011)) (node (lf 9298262528114529304756) (lf 891809494248849444) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10846928735012479320070) (lf 1135014320695902262) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4362543153) (lf 9298239976024551850036) (lf 4362543153) (lf 4362543153)) (node (lf 1876163) (lf 9002983960264349253640) (lf 1876163) (lf 1876163)) (node (lf 139104060407996) (lf 1107994372333289528) (lf 139104060407996) (lf 139104060407996)))) (node (node (node (lf 2483134469) (lf 3359031) (lf 2483134469) (lf 2483134469)) (node (lf 131403519221931) (lf 109962840309806) (lf 131403519221931) (lf 131403519221931)) (node (lf 1712209) (lf 972862741059141644) (lf 1712209) (lf 1712209)) (node (lf 68727060930637) (lf 6789149494732342476814) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9961593105864873598982) (lf 3277173) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 6936804533563976614036) (lf 138552693194836) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116164807) (lf 1044926383417786406) (lf 135804116164807) (lf 135804116164807)) (node (lf 132507192074417) (lf 891802896239460374) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 237595) (lf 13086867486) (lf 237595) (lf 237595)) (node (lf 1007667) (lf 8855247897879028072492) (lf 1007667) (lf 1007667)) (node (lf 8389402717) (lf 7674512142180183867400) (lf 8389402717) (lf 8389402717)) (node (lf 16577880247) (lf 1071965573972082724) (lf 16577880247) (lf 16577880247))) (node (node (lf 12416589991) (lf 1117004870861127756) (lf 12416589991) (lf 12416589991)) (node (lf 1459221260487163908) (lf 9150666024534118629430) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 7047258149) (lf 9002686724887965515788) (lf 7047258149) (lf 7047258149)) (node (lf 8121098305) (lf 1062968272603676760) (lf 8121098305) (lf 8121098305)))) (node (node (node (lf 1543626759) (lf 3227973) (lf 1543626759) (lf 1543626759)) (node (lf 62125695688749) (lf 123157382692916) (lf 62125695688749) (lf 62125695688749)) (node (lf 132506252353741) (lf 1044920335231418382) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104396091597) (lf 8707836058382994440206) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 819740899323330588) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526426882121) (lf 972878684984377400) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577880275) (lf 8707691947592964833302) (lf 16577880275) (lf 16577880275))) (node (node (lf 34636696838159) (lf 1080958479508570156) (lf 34636696838159) (lf 34636696838159)) (node (lf 8389140541) (lf 819750794927980590) (lf 8389140541) (lf 8389140541)) (node (lf 14832738461) (lf 8707601867903835865096) (lf 14832738461) (lf 14832738461)) (node (lf 8121131065) (lf 7969786164642314584102) (lf 8121131065) (lf 8121131065))) (node (node (lf 828759099600830600) (lf 1135039058432458864) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57730333810761) (lf 9298276011418640646208) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047274535) (lf 8560081960708442816524) (lf 7047274535) (lf 7047274535)) (node (lf 3293449) (lf 8707908156658962727000) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13490004103) (lf 3539285) (lf 13490004103) (lf 13490004103)) (node (lf 16174817457) (lf 12885540928) (lf 16174817457) (lf 16174817457)) (node (lf 1744981) (lf 1098963531162615828) (lf 1744981) (lf 1744981)) (node (lf 13503521126143666995246) (lf 9002749779680795328532) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 954862087049461892) (lf 13423108168) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076626847213796245654) (lf 100060793061406) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136903762043081) (lf 1062963871671484496) (lf 136903762043081) (lf 136903762043081)) (node (lf 139104664576181) (lf 8707908120375079010326) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1368227) (lf 918841538447507508) (lf 1368227) (lf 1368227)) (node (lf 16980091037) (lf 9150539919346505515054) (lf 16980091037) (lf 16980091037)) (node (lf 15101321433) (lf 7969822176946659196936) (lf 15101321433) (lf 15101321433)) (node (lf 136905641107641) (lf 1062958375522631728) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 59926672416805) (lf 136349911810076) (lf 59926672416805) (lf 59926672416805)) (node (lf 1044949476249747592) (lf 9150666041026793046100) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 108807751488355205487820872) (lf 8707836057283482812428) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3522845)))) (node (node (node (node (lf 1204363) (lf 3391789) (lf 1204363) (lf 1204363)) (node (lf 26941189316623) (lf 109962706092076) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062970472298815690) (lf 1071941932593037320) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 9150666052579048063176) (lf 9002686725987477143566) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 112711552966797) (lf 3178857) (lf 112711552966797) (lf 112711552966797)) (node (lf 93091568025198314593222676) (lf 136353133035596) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426915254295) (lf 936838892849070116) (lf 65426915254295) (lf 65426915254295)) (node (lf 62129722695761) (lf 9002947938064399990804) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5972877333) (lf 783715955829489692) (lf 5972877333) (lf 5972877333)) (node (lf 16711622839) (lf 1008923970718318622) (lf 16711622839) (lf 16711622839)) (node (lf 1810635) (lf 8707493781512778776584) (lf 1810635) (lf 1810635)) (node (lf 13798705064518622167126) (lf 8781442902787499622436) (lf 13798705064518622167126) (lf 13798705064518622167126))) (node (node (lf 88859811120685952352403462) (lf 1116998271643877440) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953559225) (lf 7822284278442500816950) (lf 12953559225) (lf 12953559225)) (node (lf 1892547) (lf 8781713103371979554824) (lf 1892547) (lf 1892547)) (node (lf 16510730462) (lf 8560262128882793775160) (lf 16510730462) (lf 16510730462)))) (node (node (node (lf 303109) (lf 3277113) (lf 303109) (lf 303109)) (node (lf 96218744414351) (lf 117659421818926) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750412361) (lf 1098963530625744908) (lf 53331750412361) (lf 53331750412361)) (node (lf 110016824881924623630630956) (lf 6789194530728616263694) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11678113930) (lf 3277175) (lf 11678113930) (lf 11678113930)) (node (lf 9002857884217955877012) (lf 138552827412566) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 1107976778201088038) (lf 135804116066455) (lf 135804116066455)) (node (lf 132507057660081) (lf 891803995751104534) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1269899) (lf 131954482479134) (lf 1269899) (lf 1269899)) (node (lf 1548459) (lf 7822320301741961707564) (lf 1548459) (lf 1548459)) (node (lf 6241820701) (lf 9076464691784659927048) (lf 6241820701) (lf 6241820701)) (node (lf 9150697582724241866934) (lf 8560226089090658467876) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 15637880999) (lf 1117009266760155220) (lf 15637880999) (lf 15637880999)) (node (lf 1035945575462789314) (lf 8855355995265201438784) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852564517) (lf 891802895568371724) (lf 7852564517) (lf 7852564517)) (node (lf 3162371) (lf 1062977068696698984) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134560903) (lf 3440973) (lf 10134560903) (lf 10134560903)) (node (lf 1369155862660497452) (lf 105565330604086) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 131956429430988) (lf 1107970730014720014) (lf 131956429430988) (lf 131956429430988)) (node (lf 139104127590573) (lf 6493929535256949604372) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5704491029) (lf 1335326) (lf 5704491029) (lf 5704491029)) (node (lf 135802505339063) (lf 7527172387765978988572) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288981) (lf 1071957876786708536) (lf 6510288981) (lf 6510288981)) (node (lf 2007157) (lf 1044943975268286486) (lf 2007157) (lf 2007157))) (node (node (lf 10551960982613777399822) (lf 1135001675037114412) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094009373) (lf 9150449847353957941294) (lf 4094009373) (lf 4094009373)) (node (lf 6510338127) (lf 9076545756577952743432) (lf 6510338127) (lf 6510338127)) (node (lf 8121032761) (lf 7969930279830390702118) (lf 8121032761) (lf 8121032761))) (node (node (lf 1044936280432230536) (lf 10469228572) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 119311039013063) (lf 1135017065582280776) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040927463) (lf 7674674273965792755724) (lf 16040927463) (lf 16040927463)) (node (lf 3162383) (lf 8781713147352444665944) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1006739467) (lf 3539287) (lf 1006739467) (lf 1006739467)) (node (lf 12282405043) (lf 131954281152576) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400632852) (lf 792718756635082774) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194343) (lf 6789194534027151147028) (lf 16175194343) (lf 16175194343))) (node (node (lf 2080563219) (lf 13691805772) (lf 2080563219) (lf 2080563219)) (node (lf 35737953558581) (lf 1135007169977434142) (lf 35737953558581) (lf 35737953558581)) (node (lf 136904298930377) (lf 1044953871208480856) (lf 136904298930377) (lf 136904298930377)) (node (lf 139104933028021) (lf 9076861016248450646038) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10773348923200854310916) (lf 1116991674574110772) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362592303) (lf 7084369478396991160372) (lf 4362592303) (lf 4362592303)) (node (lf 15101305041) (lf 972886380290703368) (lf 15101305041) (lf 15101305041)) (node (lf 1121531563521802424) (lf 8560262124484747264048) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 90673421238059478307651596) (lf 12080021534) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5302231115) (lf 9298276037806919712880) (lf 5302231115) (lf 5302231115)) (node (lf 13282196226605860044872) (lf 5534689832924518449166) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3473695))))) (node (node (node (node (node (lf 155659) (lf 3227941) (lf 155659) (lf 155659)) (node (lf 103915460010125) (lf 639006) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 698139315229851656) (lf 1679437) (lf 1679437)) (node (lf 16712016103) (lf 9002677718788222386190) (lf 16712016103) (lf 16712016103))) (node (node (lf 7453250302387237781643) (lf 3473755) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308920467) (lf 116561655005256) (lf 16308920467) (lf 16308920467)) (node (lf 121510599237781) (lf 972862741730230294) (lf 121510599237781) (lf 121510599237781)) (node (lf 1080995317913796782) (lf 7969822183543728963604) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5838921751) (lf 14362632278) (lf 5838921751) (lf 5838921751)) (node (lf 8120639543) (lf 109956397858846) (lf 8120639543) (lf 8120639543)) (node (lf 1117015867454554312) (lf 1099005862830047336) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 139104664461493) (lf 7969741127546529169444) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 15369347237) (lf 900827140072210486) (lf 15369347237) (lf 15369347237)) (node (lf 12953575607) (lf 7527172400960118521908) (lf 12953575607) (lf 12953575607)) (node (lf 942181) (lf 7969930263337716285448) (lf 942181) (lf 942181)) (node (lf 2072701) (lf 8781695110963702595632) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7158066364012550996100) (lf 3178801) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049777679) (lf 123156845821996) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472298815628) (lf 698140415009931276) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 15906726059) (lf 891802895702589454) (lf 15906726059) (lf 15906726059))) (node (node (lf 7527046286980775231620) (lf 3342697) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103916265447573) (lf 16107044942) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104422856248672278) (lf 1098968479434702884) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7584161841) (lf 9003056024455457079316) (lf 7584161841) (lf 7584161841))) (node (node (lf 5972860937) (lf 94568939094046) (lf 5972860937) (lf 5972860937)) (node (lf 1116998273120780468) (lf 1135039055815114782) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1728715) (lf 8559928836122088685576) (lf 1728715) (lf 1728715)) (node (lf 16712130791) (lf 7969822192339821985828) (lf 16712130791) (lf 16712130791))) (node (node (lf 15503646887) (lf 109962102161480) (lf 15503646887) (lf 15503646887)) (node (lf 1663171) (lf 7896125297933001785398) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 891790800940285964) (lf 1990851) (lf 1990851)) (node (lf 8389599345) (lf 972891882009591888) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 11074117765) (lf 11074117765)) (node (lf 8781505959783715651750) (lf 100067638165556) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192781) (lf 738675560569667598) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057873069) (lf 9002839848374808018958) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508519) (lf 138554572243056) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002144061472918) (lf 1044931880975925296) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1085498367650955440) (lf 7969786155846221561878) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 85837127663780156267462668) (lf 810742501865848876) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1466539) (lf 9150503889449974857772) (lf 1466539) (lf 1466539)) (node (lf 15101305037) (lf 7969669054559328321544) (lf 15101305037) (lf 15101305037)) (node (lf 8121147481) (lf 8560262117887677497380) (lf 8121147481) (lf 8121147481))) (node (node (lf 12416491657) (lf 1080987066810892384) (lf 12416491657) (lf 12416491657)) (node (lf 1646665) (lf 8855392024062220468288) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 6494001588452941152268) (lf 16443613413) (lf 16443613413)) (node (lf 3449251) (lf 8707836094666878156880) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355835527) (lf 3178833) (lf 13355835527) (lf 13355835527)) (node (lf 132503030849709) (lf 117659958689846) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430150867) (lf 828747553519894548) (lf 14430150867) (lf 14430150867)) (node (lf 8855504637150434525356) (lf 6493992585651732906004) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117110136283283) (lf 12080930868) (lf 117110136283283) (lf 117110136283283)) (node (lf 135801968418967) (lf 819750793317302302) (lf 135801968418967) (lf 135801968418967)) (node (lf 8120901705) (lf 127556637646952) (lf 8120901705) (lf 8120901705)) (node (lf 68727329169461) (lf 8560226081394077073430) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 15033958556) (lf 918841538044854318) (lf 15033958556) (lf 15033958556)) (node (lf 12953559197) (lf 8855337970971087274030) (lf 12953559197) (lf 12953559197)) (node (lf 15101321431) (lf 8560081958509419560968) (lf 15101321431) (lf 15101321431)) (node (lf 136905775554777) (lf 7674674293757002055728) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 11611234443) (lf 105563585773596) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147913) (lf 9298276015816687157320) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911047) (lf 972886380559138828) (lf 16040911047) (lf 16040911047)) (node (lf 3408153) (lf 9076870070726705397868) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204357) (lf 3162407) (lf 1204357) (lf 1204357)) (node (lf 8707655931444491223180) (lf 16107044894) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7315496973) (lf 792718755695558664) (lf 7315496973) (lf 7315496973)) (node (lf 136904835899593) (lf 6493929531958414721038) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9887797121270128132100) (lf 3408225) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 64324987412517) (lf 136352864600136) (lf 64324987412517) (lf 64324987412517)) (node (lf 990910679573217428) (lf 1071941933532561430) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 62129856946225) (lf 972886381096009748) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117657878806662) (lf 16107462768) (lf 117657878806662) (lf 117657878806662)) (node (lf 8120705081) (lf 1135017065582231582) (lf 8120705081) (lf 8120705081)) (node (lf 778323) (lf 1108016360619688046) (lf 778323) (lf 778323)) (node (lf 9298276040563618513076) (lf 9002758795676143108132) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 125906229502117) (lf 1080963977066709046) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564855) (lf 9298077846437966217268) (lf 1564855) (lf 1564855)) (node (lf 1892581) (lf 9076734907762302648328) (lf 1892581) (lf 1892581)) (node (lf 139104597410012) (lf 972886383511928888) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 2483101701) (lf 3391797) (lf 2483101701) (lf 2483101701)) (node (lf 91277957943850287122169870) (lf 98967723868206) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12322920481182758551566) (lf 828747552983023628) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1071986469458493610) (lf 8781388847497343172622) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 43433863667727) (lf 3285391) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702591025301) (lf 123159530176596) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415303) (lf 108862792491046) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507192107217) (lf 6125057705276382412822) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1261056277933637640) (lf 100066497314846) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 516147) (lf 7379508371979579588652) (lf 516147) (lf 516147)) (node (lf 1810525) (lf 6493920521460625080328) (lf 1810525) (lf 1810525)) (node (lf 136905775440055) (lf 936857585150722084) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 12416508069) (lf 1117002671837872200) (lf 12416508069) (lf 12416508069)) (node (lf 1459221260487196744) (lf 8265105215404137693238) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 7315726437) (lf 891794099475218444) (lf 7315726437) (lf 7315726437)) (node (lf 8389533761) (lf 1098992671576195152) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 1006706695) (lf 3547567) (lf 1006706695) (lf 1006706695)) (node (lf 8781505959233624260750) (lf 12080234548) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396716473473078755400) (lf 108862054187022) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 139104396091621) (lf 1044943974731415566) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14161207443) (lf 3441021) (lf 14161207443) (lf 14161207443)) (node (lf 93694038668630720082395158) (lf 7379508363183486566428) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 66526426882133) (lf 1107982275759226928) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577896691) (lf 891813891355901974) (lf 16577896691) (lf 16577896691))) (node (node (lf 14832345229) (lf 94568939372588) (lf 14832345229) (lf 14832345229)) (node (lf 4362575925) (lf 9298113870836938735660) (lf 4362575925) (lf 4362575925)) (node (lf 16980353237) (lf 6493992579054663139336) (lf 16980353237) (lf 16980353237)) (node (lf 66528440164409) (lf 9076843009546522525732) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 15637881009) (lf 1135030262339436640) (lf 15637881009) (lf 15637881009)) (node (lf 7047159881) (lf 9298167925027583557696) (lf 7047159881) (lf 7047159881)) (node (lf 1892455) (lf 891809492638236684) (lf 1892455) (lf 1892455)) (node (lf 3178761) (lf 8707908152260916215888) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7305658333200028598407) (lf 3391829) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12953460909) (lf 138550679928886) (lf 12953460909) (lf 12953460909)) (node (lf 14430134419) (lf 1044920335634071572) (lf 14430134419) (lf 14430134419)) (node (lf 1957999) (lf 7969732111551181389844) (lf 1957999) (lf 1957999))) (node (node (lf 810733704834072708) (lf 12886237248) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 7010591510958326464662) (lf 900818886352863262) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136903762043093) (lf 135253219041398) (lf 136903762043093) (lf 136903762043093)) (node (lf 136905641320661) (lf 8560262110191096102934) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 303139) (lf 819754099167117364) (lf 303139) (lf 303139)) (node (lf 16980091061) (lf 9298077843139431333934) (lf 16980091061) (lf 16980091061)) (node (lf 6510321745) (lf 9076590792574226530312) (lf 6510321745) (lf 6510321745)) (node (lf 136905775325369) (lf 936857585956028464) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8633859947400709554314) (lf 116558702215196) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668906121) (lf 9298239989218691383372) (lf 128107668906121) (lf 128107668906121)) (node (lf 15503777959) (lf 8707800028486463782924) (lf 15503777959) (lf 15503777959)) (lf 3440925)))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 98967589650476) (lf 1433647) (lf 1433647)) (node (lf 130305886871693) (lf 972862740790706184) (lf 130305886871693) (lf 130305886871693)) (node (lf 16712081641) (lf 7969669057857863204878) (lf 16712081641) (lf 16712081641))) (node (node (lf 95118293049477) (lf 3195235) (lf 95118293049477) (lf 95118293049477)) (node (lf 64324987297813) (lf 117661435084876) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269854716052) (lf 792723704772952100) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 7584210993) (lf 7969930269934786052116) (lf 7584210993) (lf 7584210993))) (node (node (lf 963870385950048390) (lf 16912769148) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136901614297269) (lf 1117004865827602462) (lf 136901614297269) (lf 136901614297269)) (node (lf 104576584825608356753915930) (lf 891789701160206344) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9298276040562678857908) (lf 7674638258362913259556) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10847144912193109418018) (lf 1008911880586788928) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 11806208975238779568176) (lf 9298276004821570879540) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876131) (lf 9076770936559321677832) (lf 1876131) (lf 1876131)) (node (lf 1139544861982818492) (lf 8560226100085774745656) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 106501) (lf 3408183) (lf 106501) (lf 106501)) (node (lf 97318524477583) (lf 112161863598126) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535523156041) (lf 1044920335097200652) (lf 44535523156041) (lf 44535523156041)) (node (lf 68727060930605) (lf 7969741115451901263886) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95667109314694) (lf 3162487) (lf 95667109314694) (lf 95667109314694)) (node (lf 9002857885867424759972) (lf 123159664394326) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211661586583) (lf 1062940781927301158) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507191877809) (lf 7674584207470803320854) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 253979) (lf 116561319460894) (lf 253979) (lf 253979)) (node (lf 94905178124558540946620442) (lf 9297969755648862617644) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321693) (lf 7969660047360073564168) (lf 6510321693) (lf 6510321693)) (node (lf 16577781975) (lf 1098987171736354852) (lf 16577781975) (lf 16577781975))) (node (node (lf 11879637129) (lf 1135019269370642508) (lf 11879637129) (lf 11879637129)) (node (lf 1459221260487196676) (lf 9298239977124063477814) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 893029) (lf 6125057699778824273932) (lf 893029) (lf 893029)) (node (lf 8120967233) (lf 1071975471858434136) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 2617368583) (lf 3293509) (lf 2617368583) (lf 2617368583)) (node (lf 62126769446959) (lf 131953475846196) (lf 62126769446959) (lf 62126769446959)) (node (lf 132506252353737) (lf 1062934733740933134) (lf 132506252353737) (lf 132506252353737)) (node (lf 139104396091565) (lf 8781623034677966864398) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1946329107) (lf 3277185) (lf 1946329107) (lf 1946329107)) (node (lf 93696104730988573316399126) (lf 9150404801462079504412) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5973401673) (lf 972878682836893752) (lf 5973401673) (lf 5973401673)) (node (lf 16577880243) (lf 9002839852772854530070) (lf 16577880243) (lf 16577880243))) (node (node (lf 10551816850382935736334) (lf 1080971124496269356) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4094074925) (lf 8855256906177794457646) (lf 4094074925) (lf 4094074925)) (node (lf 16980353181) (lf 9076536749378697986056) (lf 16980353181) (lf 16980353181)) (node (lf 66528306077785) (lf 936857585284939814) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1044936280432230564) (lf 1135039060579942512) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 48933703852041) (lf 7822338331533634011208) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986864231) (lf 8707655913298387664908) (lf 7986864231) (lf 7986864231)) (node (lf 3326217) (lf 8781695132953935151192) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13490004101) (lf 3359063) (lf 13490004101) (lf 13490004101)) (node (lf 1080969475564880044) (lf 116561118134336) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 7852466261) (lf 1107970730417373204) (lf 7852466261) (lf 7852466261)) (node (lf 110620845065368920025317422) (lf 9076536755975767752724) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7822230220957683957892) (lf 13423370312) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361651826838) (lf 1008906378532012062) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622493385) (lf 1071971070926241872) (lf 123709622493385) (lf 123709622493385)) (node (lf 134706483601589) (lf 8781695096670051434518) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1400995) (lf 954862087988478004) (lf 1400995) (lf 1400995)) (node (lf 9298023808193998979228) (lf 9150593962542034059310) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101321425) (lf 8560117987306438590472) (lf 15101321425) (lf 15101321425)) (node (lf 136904835801273) (lf 7969930285327948841008) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 59926672416781) (lf 138548935098396) (lf 59926672416781) (lf 59926672416781)) (node (lf 1044953874296258696) (lf 9150666047623862812768) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 13282196226605860044900) (lf 9076842996352382992396) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3359007)))) (node (node (node (node (lf 1335435) (lf 3457325) (lf 1335435) (lf 1335435)) (node (lf 61026184060967) (lf 112161729380396) (lf 61026184060967) (lf 61026184060967)) (node (lf 990906280989769868) (lf 1098963530357309448) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1925227) (lf 9076473702282449567758) (lf 1925227) (lf 1925227))) (node (node (lf 774704907278172292) (lf 3211625) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 101716973740197) (lf 138552156323916) (lf 101716973740197) (lf 101716973740197)) (node (lf 12617996333166656897046) (lf 972867689868099620) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 62129722695729) (lf 9076734914359372414996) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3825393673) (lf 810737553593761820) (lf 3825393673) (lf 3825393673)) (node (lf 12953526453) (lf 1080981565829988382) (lf 12953526453) (lf 12953526453)) (node (lf 1810587) (lf 9076428662987640897544) (lf 1810587) (lf 1810587)) (node (lf 113038991888536552793096246) (lf 9002803831672416895012) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 12282355879) (lf 1116999922857476160) (lf 12282355879) (lf 12282355879)) (node (lf 12953559217) (lf 7896071254737473241142) (lf 12953559217) (lf 12953559217)) (node (lf 1892515) (lf 9003074032256896827400) (lf 1892515) (lf 1892515)) (node (lf 16510730430) (lf 8707908139066776682552) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 9463472261) (lf 3359035) (lf 9463472261) (lf 9463472261)) (node (lf 131403384971431) (lf 123156980039726) (lf 131403384971431) (lf 131403384971431)) (node (lf 62127843434569) (lf 1107970729880502284) (lf 62127843434569) (lf 62127843434569)) (node (lf 110016824881924623630434348) (lf 7969786151448175050766) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 11678113926) (lf 3342711) (lf 11678113926) (lf 11678113926)) (node (lf 9002857885867424645268) (lf 131956428636256) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571270) (lf 828759098861748272) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132506789224625) (lf 7674593214670058078230) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1286173) (lf 136352529055774) (lf 1286173) (lf 1286173)) (node (lf 1548443) (lf 7896107278036934131756) (lf 1548443) (lf 1548443)) (node (lf 8389369933) (lf 6493929528659879837704) (lf 8389369933) (lf 8389369933)) (node (lf 2039929) (lf 8707800041680603316260) (lf 2039929) (lf 2039929))) (node (node (lf 15637733513) (lf 1135023665269669972) (lf 15637733513) (lf 15637733513)) (node (lf 963880284776317062) (lf 9150503900445091135552) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 827429) (lf 7674584201973245181964) (lf 827429) (lf 827429)) (node (lf 3195139) (lf 1099005865715728488) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208302727) (lf 3457357) (lf 11208302727) (lf 11208302727)) (node (lf 1369155863667154990) (lf 109963377180726) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 131956429430984) (lf 698140415546802196) (lf 131956429430984) (lf 131956429430984)) (node (lf 130307497500845) (lf 6789077440436839301140) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5704687637) (lf 11544059948) (lf 5704687637) (lf 5704687637)) (node (lf 101717107859607) (lf 7822320292945868685340) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385289) (lf 1098979474550980664) (lf 5973385289) (lf 5973385289)) (node (lf 64329148440629) (lf 1062958373777801238) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 86441664369572064459407374) (lf 1135014320024813612) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8389107757) (lf 9298023799943902789678) (lf 8389107757) (lf 8389107757)) (node (lf 6510338079) (lf 6789194527430081380360) (lf 6510338079) (lf 6510338079)) (node (lf 8120901689) (lf 8707836071577133973542) (lf 8120901689) (lf 8120901689))) (node (node (lf 1044936280432214152) (lf 94568469331996) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 128107132035271) (lf 9298113886230101524552) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 7969822179145682452492) (lf 16577798375) (lf 16577798375)) (node (lf 3211535) (lf 9003074076237361938520) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9597722763) (lf 3277145) (lf 9597722763) (lf 9597722763)) (node (lf 12148170899) (lf 136352327729216) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771155) (lf 828747553654112278) (lf 134704738771155) (lf 134704738771155)) (node (lf 132507192058031) (lf 7674638249566820237332) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3691175955) (lf 1335374) (lf 3691175955) (lf 3691175955)) (node (lf 3825655861) (lf 1080969471201902622) (lf 3825655861) (lf 3825655861)) (node (lf 1008925627905638600) (lf 1062968269717995608) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 136905641205973) (lf 6494001601647080685604) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10773348927598900822020) (lf 1135006073083625524) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362592287) (lf 9150404814656219037748) (lf 4362592287) (lf 4362592287)) (node (lf 15101272273) (lf 1044943974328762376) (lf 15101272273) (lf 15101272273)) (node (lf 9187586568371679461560) (lf 8707836077074692112432) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 90673421238057828838834188) (lf 12214255646) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15772262603) (lf 96767426125872) (lf 15772262603) (lf 15772262603)) (node (lf 13282196226605860028488) (lf 6051198666989325418510) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3490079))))))
set_option maxRecDepth 524288 in
private def p33684 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x464401883b5076644f423c917f08ea103c7a18e6d1e8a36fc15782cd008a440c75b5193843e3c5a8c8c05302e21f443ea88c71116214c40b819b0bb63d148bfc031076a44f423c917f1e860abc736518fa30a46360de8f24a3171fb43fc518983da0d328c3c5e10e7a1b3c8c08f42a1b7436c4295185a2f6460e0958f3aa30300c489e517f80620ed489e84751e86170c87b517d82e2176c166819aa2f717841d283e3078145e68ba8712a2ef04948848e6ca2eb11d41da5173919a223c2b95171872a097a8b7c2e3022145b60cd916b901e23143e79169806201ca8b3c1cf1e2d457e093915ea2cb08740cc5163842e03028b0ceb722bf4124736515d9e76456e0958f24a2b305248abc045015144ce8998818a2ab049c73644b385c612cc08851538bca1d448a8d11b1e85453e0a4816ca29b047c75b514b8016005c2449149855e03d28a3c73d0bca429a8a2c5230839450e3a28f44a283087c0cc513f8b421c3289ec5bb08ee0ed2263c6830b5513162628521098d44ee036904ca273119c261513788f20ed2879c045029243ca89ac2cd223944ce42388a70bed44c61e3912f8b6617ea896c3a102c544ae44587d485ef17ac03083c285eb0bd41a082f6a25300fc87d50bf82de42fa893c70d050219b288ec1712239449605887e1902622ec3f0512389620f0a890c00f0016043288fc00b021d44762ea80590335446e36787690e7944661d283bca22f019c1e042bf8e521cac08842bb857e0cec15d5115895e0ef2889c519022b0e3c3d04111822a005c08847178e56423a388c0c701dd19b638b85930e2119a633685910cd1444619c87a2a21f11442a38426903f22c440f510d80fe027a16ec6cf0e1d0b6616e82d90699442e1c682eea213031c08751078eba394a882c847114d05f60b7803503f205f2881c0c701e9440636490ff8c4619aa87ec07f016d43ee03f80a2a1f3031c03f8026a1ef1b3c38950f582ea06ae2f681aaa14b0e248524839918620e2879c07f014143c609e8139014111a623486daa1df231c45950ed80fe02e2875c17703ce009a874c2c70335439e00c85aa916b202445788b4a1cb09f41a650e3867e0d2c10550e182ea17a42d54f5b80a63d6a86fc0bf0f9d437686e8a5b0dc2294286ec6e30dca2ad2402c073100a436e46387d0a1b32284415c8bb1055435e2fc90d58332434e05f889c90d7222c4354827918a209a868c1e50489233e4678871918621c2460c16f205a06023e3c7c71181433e28f852b083d43360b7817ca197017403c50c9848a1a1a863c5b307960eca862c68703ca0d32861c20106994306368852ca17f0a4c2da803902fd42f62d983cf0bf542ee38487928153031c07840a5814a003405450b98ad61cec3d050b78f3e0b8412650b5826e0e0c081815aa16704dc1c280af02b942c630a84530d9142be1c590ad8e421e82855c7050de616aa854c38b0ad21e842f283690a921e5431180f2a14f15a485150a583ca099412550a387161e8a850c4a1213f21ec3fd40f98aa61e52079c7930f2a1b3c2e385aa811b09b4361400781e6003c07c4005800e0014205808ca13b007400b80b88f8300243e087bea13718a4202509780d6425a84cc7210f42148436d47e991861fa284bc3a5097a17ac1e2509587221e92849c6950ba217f2848c5b502f9419e1d29066a11f0e3c3cf508d89121402845c4af078542261b38164a10f1c7c2c385faa10b05ac2a58162a0c700048315083850a0d32840c3a507be17841e1507f84fa0bc283ec4b1078941ee1b78373032141e60638112907b22bc41e506d874a41b283bc4670a5922ae46288aaa0eb316429650739116215a813c74d204d41c64638804a0df0a2c193506d89620f741df506b87be41a62f0905aa0cf12c41ee83c2a0cb03241a6480d80920acc07a47c58f8a2032043c13d010d418e2d985fb20c3408c1da505f880a14b243fc8af10fd41761d283bea0b70e941e050598bce415e2f78246a09b0e948265055830a009a823c38907451fde82387f6a0a71f243fe505181720074086504f835617a42f687a4a09b17bc1e0504b82ea06aa824c0c70219411e46a888ca08b04fc0b250438a9a123a820c5eb207f0e941e2503d874a17bc1e2503b82ea17bc0d550398a8e114420f47db91761f6a3f1c8af0fc522a645d88a8a06f1b3c38650358a8e107a819c54906de1e52818c8c710a521de46a887690cb1fb444747c98f92219240ec8cd103921ee3e3887aa05f09a41d1502d90ae222c405502b9062230c3f75029864a186c3c05027800216cc1d990258bf6408e42988c7113d408609e80b8a03f095c51a501d8c46199280dc1e5048d23462ef861c8cbf079432f818704191f2e3e588d0a03305dc0bc834ca02f07941084fff9ffe2a3280ac33d048d404e1bd8ffaa023212c3f6c8cd0fd9403e0c1836b041520be466882ea01b0e9c1d4852ca01723dc47a8026a01311942505007874a179c802c06b0781400e0f2836b0699400609a854302853ffe12c8a1c9ffb2a140578a028f9b1f3443b84a09ff709ec1684ff9900602fe462880e817b02f400a80be904722c4411482191aa20827fbc0c7004d3fd62338490919723344654ff390923fc646a87f68fff22543ff47f386d608323e5c7cb0fe53fbe515808b15393fb609b855f06fe056a7f5c3ff0839) (ReplayFast.packedGroup 6 0x3cea8a9d13122de215a8a8c4b31e76049c6a95131a0be3ada897d011072d417e2598f3b0242354a45fc4b323be3cea44cc5ed05c2446a42bc4b322b63cea3eac06b207912ce79e8f171aa60ba479784b3093212bc2588f451d6e014408f8f250faa215c843915e90af0b348af47d585d212cc79784af228519c62e988be89673cf478b8d5322ba12cc029915e896745747978d5305d219c475b87d510ae12cc7a285d3113245847364f3f82e2089c0cc489980d60ba483c82c105be3c140b8819b1032211c45385fb226216c48cf8f430eea140a42bc2e9228612ce3388eb7096645723eacf2f0ce23adc035915d1aa60ba43e887d70faa478c463884711163c1442988a7102e05c42ea819b058241e4736802d10ae3d148ec912e90af01ac83c8e6d05d217ac88d8f430b6211ec1da467185d2478c78285d50ce23d1489a8819108e229c89791db0ce3478c7828d5322ba3cbc3b781191cda19c42f582e90baa05c41d28c9d0b6600c42fd889f113a231c46288530f7e203c1d99175223a101c28082c101fe15ec2ba873d0012168436a807b20bd19c62f582e90baa16cc01886710bf22274462880f223a1d4416091508ce31dbc17485d502e23cfc42b888b1132205c0cc911d05821cf48a986cb1e8219c42c64f3f8ede0ba43a88f43055e3cfa8f1d1e122b945de34885f8a2bb3c948ae8f2f00d645dc6a951ab82e2066a8bcc1710baa46aa79fc2e922f2171c34d8f3ea3c33cf40da8f16a3b747647a2515f836a3c12837c39320dd454e8a982e8835701a40ba82ed0355421e2ea81710336206442388bf914e22fc8434f3da3b6354c79e8f2f05d209442f881d900da048475b82df22bd477e3ad82e8a3bb05240774377829a0dda8add15b1aa5476e6a9915b1e7b3cf479d514182e245028ecc74505d1475e2ea9164a3ab019c81f51d38b66174434a85f8a2e745cc437507d8d4e0ba279ec25105d217c40ec8f3d1d6e01a479783a50bde41f28e7c2df02214736101834ca2c300b40394f3d84a20ba42f881d91aa60144797806d0bde416c1e39005095e3d142e98f3d220b00c4452888b0faa01ca802c06d20793cf63a291308dd31f5c88285f8877b44143eb42e99e7a3cbc2f083a505d20f1c1de91d51aa50ef679e8f2f0bc20e9417483c7200a0ef437482cd22c23d128b6c4b922d9448e035912289031204296514d8bc2452e1d291d2877b3cf479785e1074a0ba41e383bd1e760484802d0051d6d0ef6374817100a647347a285db0336206442388bf05d20f1c79e8f2f0bc245341d291cf00d63adc08c8e6d22963d0c3668741077a1c7a8e6c2e9078e3cf479785e123a23adc8b0d1cd22c147461d2806b097a0f0a1dec4990779473679e8f2f0bc20e948e882e88dd33cf479785e1074a0ba41e391cd1e0918ce31986e8a29b3cbc79e85e105d20f1c1d2914d23ab01841e051d3878e0f028a6cf251aa63cbc8e7806b229947461e39114a39f3cbc17483c720d23cf28e6c06d0781472e1c981628fbb23143ee48ad917622b28e4c82704b946c60b891b0a2d315b48b3c39302d520fe46a883f066d457675b8f25023e354a174cf3d05d23cbc8ae80671c5201846a9806b1d6e01b4782804d003645848b383e30bc245a43ea888b102e45942ed91151e8945760308d5300d645725a4c789169145960b89164a38f027407851c5858204428e1c5c10c461ab433351c18b421a1a8dfc36f056946f6160904885d30ba46a98f3d1e5e46ee1d285e107ce0f02861c71f2186206224bc4890a0d124e249851b092d46e60948e6d236f010403c51b586ca082a8d9c5910d0d46c60cc825f104f209c40751af867a09128d6c03f00f146ae162819aa33f12248cf51a9863e058a8d3c2af09121c4a153c2a705420d32874c17121d146961d9840f1e7d468e1578006a33b0524050518d8292058a891c5e1074a448a8c2c57b090e141a891c3e32245460e2ce859f004d45b625a852ca1170e942ef83e3211545768a68f249167052402280a08b130da43c842e99e7a22cc2c4858305d245747a291831e0a45b47928773233d45b602982c722d9460e8c6918305d21dc48cf515da2ba0ba235dc7210b550ba62c48583233a3cbc8c28f4505d23c1402991690faa222c40b819b03320b1c35d8f24a30f1b4c1a651858b064674797917b1e7616241748f0500a645a43e887d5118e222c42988170336066416086bb230e3c9425e914c85d346348c28f2e85cb0b94174834ca3431ab48cd519f8b763d0a8cec5b71e7d45763b5876d22b9430e42388be912f231c44b858c8f1b198c333878d2185464e46288b6a2ff0524078516182423cea459cf3d11663cbc8bd8f3b22fe4614792876d1e8a06f4782817100a6176c8b487d51116205c0cd8121024e0b048b0517fa2fe3d148c28f25037a3c140b880530bb645a43ea888b102e066435dc6bb042e17840e78f17043e466c7a050e98bb643a28c7c6230ccd45fe8bd8f3b231e3c1402991690fa2231c429812b22fe3c9235dc6ad0d76464c7a0519b8c461a1a8ccc6ad0bba1a1a8cbc2c1022546561ca825aa3230e443d151798d9e45e2881c6ad0d0d22ce79e8f3f1e5e45ec79d918f1e0a014c8c28f2522d21f4446388b32322440c3b687731e8a3d0c366878908ee1ba2881c7d1118e214c88151918fa2231c429873f2207)) (q (ReplayFast.packedGroup 6 0x74c791800120ce424488881d11d6a01541628f15043a1aac1ca8826a22b175479951118002424482850d7820a299a86ac21d016542e67348f291e4e1d3c83e50b788f2413a5b9cb7302162d52859c5210b0142a62c183b2a13711e45434ebb90d22152759ceb91d663aec75785b300ae22f22ffc89d0bfb17fc2c185fca12710a479a509180c241723a7c74f1e5a1d2c79448d580c22352843c5690b01021e2008086a0f7326c296506d88160eca833c05d2196003c08750618012214282fd0231e7541461e58f32a09f3cec2d9803b20c140ee2ea8f43202702fc7a2c89d1e753d0e02b91d69e8317540cc486b90d6229279dc5b30bf13cbe2f383c29e4b0f2c71647e180ae08740cc87e101693c5e35486991e95209e12f882703293c1620590c69cdb1e0c36787809c533cc40948e6a8e9f1d3c3b08f4e9b7f18443b587710db616aa059c0b30fc206626a9cf150d523cca46bc5ef078523562f083c28f1b171c3c644c78bca131a466c38f216d231e02291e4918b175486b48c38baa424a45ec5d5210d22ee0319050916305d482748af809e475a44dc05322c922563ba91a6912705bc848488ba152429a0a1c1350285055e09b815682bb04dc0ae478b8f0a1e2a0c0c16f030105fe0b7817e828b04d40a24147826a051a0a0c1350281222617e901282bf04dc0af415b826e056a0acc13702b106760b8819c832b05c40ca419982e206620cbc171032d197e131865e909f0f3c8f64801909e20023fac84f0fe921ce44a8892908f225443947d7908e1f5a3e1c88b0f85217e458885e9063230c4184843919a210a3dec8cd0f79216e466885a908b2354422483591aa20d2443c8af11ad221645788bc90d322ec43447d9918e1f62004c8c50011163644d858c8a2f222428b4883910a145a440c8870a2d211644085169087220c28b4337908a0cda420c843066d1ef6420833680131ef400447c38f86002264ec5a10cc922de2f3911890a70e9488b417d8b7205f2407c56922211d361d3909a8d97159485944bb80d641b2245c17320f511ce035906681a704ec06941ef82ee07ba202c3a70809054e09c8152832305cc0c843c3874a0f0a144c1790511100e1d48472878b17ac8e843c1871e42e21dfc06d20750ba61a3834305e100060008f2e842b067c05e414b88ce12fa000cd5305d2417c6a9821500ba00048f882e9212e3d142e985ef074a0f1424c85b3078e17ec44f889d118e231442988b70e3a085400085ef074a354c02e83c5097612dc84b8f4503763c948f883e51e7604a473680c702ea010401382e90b660f1c64e86cb0d9a3d0c0a5852d0806020c2d58dbf0b8e00dc8d2414b8296122c054400185d2354c1df83e51e760f1c78285d502e2085402e9115217a39b444f889d118e2314429880f07823c943a680010332085c0e68f17043a457c71443c185d216cc1e385d502e2085484b8f45058e421c0cb8057042e02f471443bf9e0a0e946a9821500ba0efc1e084b10b3e179c79d8f4122863c9417485d5074a354c10a805d21aa38a41e790bd222a227c73688c70082031c4299149004d450e6a9821500ba46e282fd05f1e760bdc8a150d585d217540b88057044e456c0cc507d879e445282fc21505d21d843a587571e4a3d147a18eb7897a20662f587bf85c6446a3a6c215018e354c02082e90b6643520cdc5d502e2417c0cd42159aa63adc3a6805f0f7e3c9408d8e6d236e1efc7928eb702463cec6a983e51e5d083e107833d04291efe6a981bb0e9b3adc782874d0f7e3cec08e8e6d05d2354c02c81cd1e2e1efc79d85d502e241f4714821d0332206442388a705d2477c85e507d9e5e354c020806105d217540b881cd1e2e01e41e385b320fa17e444f889d118e2314429880f0332085c8afc0bb2293354c02082e90b66007403f8dbf006e43561da913d08ea45247a14f3d879e3cf245fc5eb20b51efe6a98f2f05d2175417b8f45059a476478b911d1032211c45387451aa6435417485f70d2a47ac7a0474d9d6e3c1402c82e922be1d341e78f3a8e9b3adc782805922be0f1c7828f251aa63cbc030874d23ce3d023a6c2c505d2354c79782f71e8a1d342ea90d5223a206442388a7117d162e44f889d118e23143df88b70012162c38f515fa2be3cec75b81231e4947c62f78d5323df018482d51ed80763cf28f2c14901de478600e809ea2bf354c79782e921aa0bdc7a285d323c247ac7a091e51e0a435c8af51eb87ca47a603091e78bce416a8f2c3e500c241328f1c5d320be44d28f0c2e91aa63cbc17b8f450ba60f9486a80611e4a421c8268f0485ef0f941d284af05ed476e3118662a3b307346a942eb85d604328cfc28b01e945be4238818a2c3010486550d58b660ba2849c1712126087c86a515f839a3c5a8aec05b00f1455600680baa1af05c410f869521ad454e86985f8a2a31a9c2fc51318bca188c2d55115807642f48118f3ca10f1d34874905fa1a617ea6a9cd5305d20f4c25948bf8d2217da437c5eb2229215e466886e8967354c42b8f0500a60ba442b8f051e5e22fc24c84b31e76477c8a88e6d20be3adc25e806b1e8a46f48434857a3c2215a79ec5b3226d22fe2598f3b1e7a3c5c6a982e910ae22fc89891531e8a174c8aa8f2f00d606d483c8f05058205c4029819b22b7206442388a7217945566a984b322aa) (ReplayFast.packedGroup 6 0xed40bf8475233d109e2ea88bc8843108428e8426903300ec40c48a18482209e2f4904a890f417c7824481890e1202226c28b000d02d637685aa8007000c6db8e268007000c0df80b48407080c3138bac88971aa43498f1c875f09f415a40b5800606ec41380b509962c6c1f2800300be0f1c000844b1c5217a40db8f151aa636b42fe889f20623c146de803f078e17f444f9031114220ac79185b3075e11341608e31209511361e385fd113e40c47828dbd114620f44508869089a39ac0a4800701e20a2c00e8311233a0e4c71743af878e11d427b84fb075e10e4560444d878e17f4451883d113e40c42d9803b1c660ed2225c827016a0f9479184cb1636000c02f83c7000206dc78a8d531b5a17f444f88a1206220ac4348f05089611346de84070ada00fc715821704423cd42f4904b058239947358149233a007455484fb01e139962fe889f206216cc01d8e65076a174c23a847b1e7214043b38f369ccb17f4451883d209e38ce1ca80df062102d600181bb0006017c4138001016a38a42f4903f07e138c610b91709c5f456c0b64e2189a62aea435c28508d102d67108827078e00046db8f331e62354c43585fd114221a422680b51e6138b60f685aa9c57459c12f4e29a07a424a712c49d0e3d38860db80029bff088451c4dc38b32198a6dbc00300be40f26d6c75d1e4536963158bad810207ba58dcb1b1e660fbc7984b1b87ca0f9c7a345f5a04617d2461c703091921ae79987611e45219e20490c6903311e41d847e1871e0d323abc13f0e9f15b40b240d79636040c5d640c38a921e3a05ac4d3154501ee2f3903e806701648bc4005855e1232001c82700ea000c1f783e703a63c8c7988e290246442475a4003904e01d403b83c7000200140eb80c31c5a3c6c79983e51e8e02d43a780331d723c2479980d7074a087402b91650fc24354408807b000601f4818913d1b863d343ab8f4f0bd6446c18c81630292047473847579d723c2438c82cd093a435c4838a3d023a009c1c68e7101920be23a7cf47021e442406784e109ca13645568ab70bff151424740b5878e38b47848f1b1e660f947a3807501ae087402b85ff1d721aac2b8844d10ce1f7405f80b5020606522ffc0751c5a035c0eb8111063a2aa2061c00503ae209c00080c30bfe1d3c71383e50eb638aa3a7c001104e00140eb80c30bfe1d3c7818827078e00042ea88bd1e291d3e1e383e51b4a1d6c78345ff878e1d3c03a83c707ca17fc7108e231c5601642ea88c30b6642f471791e30336228c2f38e33058221fc88d87571c6117fe2ff8f0d10d63c1a2ffc0550baa17fc78c85b3217a478c0cd88a31e420b0443f85eb22363c7c3abc4770ae2041c27440c3800a075c413800101861d5c7138001104e00140eb80c30eae3ad4781800100ae47142ea83c7235602fc6a98f448eaf0f1c1f28dad1b4a382c715874b0eae38cc40c8e309b5b3abc783874b0eae3c4440c8f0e9b4b17543ad8f19117b3d0c35490128187075c1e380c30e9f389c78185ff1e29030e03a8077078e0f940618e0b1c4238ac2ea85b320fa37fc063907905820c540cd80f508ea418a061c0c31d5e3bfc7868f070d5217f444f88a1206221a4782884f089a36dc732856d20f20c648a740c38bfe030c78c45ff9e861aa405f85fe8187175402b85b3217a41f40cd889d058202fc7a18eb120f2399a002c827000a030c79981cd07ca3d1c0918f288893052400340c3800a073441383c708923884712805901851126002882700ea00043a784490b9e40fc7814449839a3c043ae8f030b660f1c2fd889f20623c146db88a110d201d41f28f0d1e0e41f473286a50ae2112420384091e16052410280a48e9f073445e8da51e4601d41f28f2720821d3a6d2c1cd0b6601d41e391e31e5a410479148bd80aa0f1c061c2c5117900160e68827000200147058e211c5a389471385d500ea0f1c1f28e2b0ec241f485e8dff113e031c81881131e0a0b046d2919720c611d48ac4005904e001475a81cd00ea0f1c8208eb2800b209c1e380051e663c0c88a80570002030c8e291aa818702fc44e86a51e75001600281cd104e01d403b83c707ca030c780805722123ca42ea8f271cd242e4427907d0bd6214439f8757017e3cac8d586cf05821cf2061c00101863d1c09491091ce1030e0618f07025236b2061c0570baa030c2d988bd05820c1c08985fb003a031c44f8e771cde40c401d90c68187015c09485b30186465a7a5c54708393c36214903f0bce3c3273bc4070812028c1028f48917b16cc3ae819a818722f41608113018e425c73b4005904e01d400080051e6636f4781817100fa015c88a8037018536b68848e64800b07344138075078e00041f291090009035e214903f0bce3d2a019c5cf207d00160028dad22bd00167838e6f1b823d1c0b88057006601f4782885110aa00243ed80d7000936b60948e651b5a39c42ea8f050b661d8481251978b661d840cd515f9e023ca42ea90972171030e7828851017e00248d580c3232d21ae3528571089a21ac2fe515b8ada101c2275149a0623c1601b8f04a28716ec1da51178d4a17e2413d091104e419c75a8a899512041450151119e32127479050518b662312792ca89020e297a413c82700023c9446a8e26904f209c0df882700be235c8288000904f424478190912222))) (q (q (ReplayFast.packedGroup 6 0x1cc0158dfa9103104442f8880918f22f46d088c700a2014c77e8e2b1ec5231e79588c71ce23f4c45e8da1207a00c479a503d917a0f346d04f359e6a3e2c7f388c71ce23f4c45e8da100e61f443e787d3206202fc415904f1ec6417c81e8dfaa0bf3ce40d98f52a07b231c033807f207a0302827c5d9228140f60228f351f163f9c4638e711fa61a6410b825d03e2052488648c79e6a3e2c7f388bd1b42396c7878fa5118e02fc81281bd1ec5231e7878fa5209e22f46d08f351f16013c3e7880300e6231c7568e6b9cd63f0a463c8c71bf60f1c45e8da1079a0f447e98fe10eee15fc28384891fd216ec788903c918f413c0e48f531f8639ac75685bf02fe433414581f1118d413e45e8da1005e40f60e48f52a04b176444d4f47852a3d1a787c8bd1e1e3682811c06b20d1404e2038f4f8b7e0eca738c5e11ce13c9e2ec802b1e4d3d360928fa49e8f16f40bf4f458fa240c479cc5bf20d93cde1ff862e9e6b22f46d081cf1f4a3c3e08f812b1dfa3c3c7f04f2d8afe117a795ce6b1d593ca62ec80531e4f089c03990df033139de0938fe09ce30f7c4294e6b917a368408c81271dfa448c7f04e2b917a36840de91231f4a04ac7f04bad82323bf245ec8bd175a3f0c03083e523592eb645e8e6b1c563e940dd8f63175a3e2c7388efd00b2074c7f285d5038e3d4c6fd803503e6224c40180bf22ca396c02d8199042e455403c4e719bf638ac7d288bd175a3e2c0e381d303763d4c7f28f630b6a07cc2ea8f11100e41c4415889f1ce23f4c35485f904ba0f1c10f8fc31fce12c445b4e71917a12ec7e14e2b917a39c47158f0f1df938ae07d8bad1f1638ac6fd8e7105f6072c0df8f53041e3d8c17a81f3058a2862715c8bd1ce20fbc01f90cb1dfa39c40e58f53007a16fc0df8f631c5639dc4089071219a3c340bf81f11d5a0a2c4634f238766408c2fc4e719ce21d747f24e2b917a38ac7f285d11fce47ac7e14e2b9c5622f2738c8bd1ce23f94715c3ef1c553c4601a81f321993c3e8918fc29e1b00ec149817e9cef016416291aa9ce32eb47c58f0d1ec622f42ea8fc300c20f9473b85b30bee227405f8e7100b23bf425890909ce317540cc821f1ce1220e43888829e1b017c786904d1f853c3673588bc9cdf39bc44f4f0b84ba43642fe4f098a32130a75ad071113e17e2717c03d0b7e44dc1498dad90b21f140bf48bd917a3f0a58dc1bd1f4922f66d6805d1fc22eb47c588bd0052010c020803f1ea63ab46fd847903e62c6c0f98e2f20d23f92717c3cf1d712c6e1e38eb8917b36b47f088bd1cb60e9402e8bad1f162c6c7b190cb078e0f9c1f08fe51fa616cc2ea86a90bf2121c44f8dfb206201fc717884f1ea63ab40b98ff69637017403c81bb1f4a05d41d2805d175a3e2c1e383e707c23f947e987610d5217f444f9031109e3c1475690f91bf522f66d68fe1175a3e2c05590cb078e0f9c1f08fe51fa616cc58d86a91ec606ec7d287610bfa227c8189071109e3ab406381b111793ace02b821d0baa46c273bc6951ce136b673b8dfb007e3f0c0308dad1fca0f9c03c4eaf829205926d6cfc300c236b473b8dfb007e3abc7b1807916370f1c58d4eaf9dfa3acc7f04db786e208326d6ce771bf63bf47f08db71ea63abc75a8f63037e3f947e183c700fe016c6d68e2f0ba23f9c783c241016d3ad61e38db71ea63f0c1f38fe51b5a17547174eaf9cee37ec02d91ac9b6f071c6db4e779dfa3f847578e5b1d6a39da781c04300f139de02d8e769e03010c1074eb98b7e433481683b49d6b3f841e38efd175a3e2c7598f6302463e940e381d31ea63f9401a81f30b6a17544499071113e3f0c2fc83e10d523f4a759c1bb1b6d3abe757807d1dfa01547e1808907ce0f847f28fd3084200dc2058f0511f2281442880fd00113abe75790911f853abe77e8fe1098a018473bc079008204747564e29868608425d6cbad1c5139a603091ba96370f8458d4e2782fe3d4a5d6c1cd1f4a2eb47138ead03a2070c7f28f530baa42fc2da8e68975b0f1c5d68e5b00ae389c75681d11fca17547e18061039a070c7d28f53217e200c05f8199044e39c68f38fe69c573f0c03090689c4f3f0c0308e271fc20f948db4e278082389c77e8fc3099638aa737d07102fd38ae02e8bad036e01e47b181d1078e0f8458d8fe49c4f07346dbc1231f492eb602d81d1039a3f947d28e27175a0f2c1e78fd31fc23f0c8db8ead0976046c77e4bad9c4e070c7a981d11fca36dc6fd80350b6a39c40e68fa5036e39bc5d68e2b00823f4c3448ead217e202c83983b3080e116a713c3c71c4d39c62ea8e289cdf016c03c8e2783a206dc7f28f631b6e17546fd8e6b1fc2389c44f90311e0a3f0c1f08fd29cd70f947e14e69a0e2227c732c75d0bf538ae7b185d51f4a121c79d8fd3113e41c485f8e2b1d5938ce00e80f49c57010402d8e2a9c630f8403c4db79c623f4c6db81b703863d8c7a985d5079638ba718c05b007e38ae71580789c5f00f42da85f9113e40c483883b3219a101c0f891289c570f847e14e29836e3d8a713c1cd03863e947a987610b6a17ea6d6c05b07c236b47e94db780b636b634986a91fce3e2c6a9c23b21f92eb601f8dfb0d4a121a58dc0771fa63f8472d84271f16015c2d985d5039a3e943b0919720fa17ec1628ead113e3bf48189071018e070c45ecf53007a) (ReplayFast.packedGroup 6 0x20e43fd50d58a923f82831c5e501e521d63fa887482bf1594057815e9fef060c15b4fe988ce13027f2c3fd08613f8632b87949fa701ac8244fc3a0a610c27d2c5eb22313ab675684309f17036c0a14f63868e08327a9c343041911fe23f852c851f041c16841ff851e07fa796c83105353bf61ab8539011603840a34eada0a6057a73bc4111c57217c3f84dfb8bd647ba6d0c4050a59354e0cf8244975b01ac82e48d58b7e3c42463c3e711a90aae02280f7027205442964215918e0aac10a8e271f8522f60318ff6842b08547e146d1900a3c4210ac8bd1b4200c410a83c7175a231c2ee82ab074a019c1f183df21aa40fc7e987d1206241c43688f5303923cb47d246d1917a36840188fe1078e44f47f482150c36184c15585bf1e7205fc89b83b51bf60a2c756847500fe1c4c02285a90da2009c2b580c709852eb610a88bd1b4201440298efd1ec638ac7e142158556231c45e8da1175a014c7b182151f852eb67e18d531d5a231c2f382ab00ce22f46d0903f175a354c75688bd1cee36826a9cfc3118e179c1558067229622f46d08f8b1aa637ec0158fe5225643527f2cfe50b663f0c7c588c70bce0aac033914b114a418a6a9cd531ea601240b983a50556019c03f8027018e3bf44638fe50bce452c45e8da1006216cc8ad912b114a45c27c5cfe51f161d747d24f8b9f86231c2f382ab00ce452c45e8da11f16229489590d50056424c6fd4f8b9fca354c7a981af1ec617540e08f8b1f86231c2f382ab00ce452c88d517781920a228b8cfe5118e179c15580672296418e2fd85d51ec6090483183bea1b343641a64d539aa63f0a8afc5b5005e1f443e79071017e224c0bf8f4106ae078c4205143805e20148864d5382f60aac46388bd00ce450c6fd807f1aa63c1c0ec515b917a36848a7c05100e5450e7f288c70bce0aac033914b117a3684017817b2286094488681df03b2202c450912b05be01cc0288efca287231c1558f8b047708ec05e4f2d8556019c46385e7207e22f46d0812b023e3f842588efc842b019c10a88a0908317540298f41235609ec1c0822f10462102735c5d50b6a1aa42fc4e5b8ad21e82713c06723cd2eb62588bac963711ec8a142aba29e3cb445e8da11cb6013c0188073225622943e780bf16363d8c8ad916523563e2c160915f1fca16cc2fd873f05560e8419342aba29e3cb445e8da11cb6013c01880730fa241c4735828b0556389a8afcb1b1ec622f46d08e5b009e3cb401880730f9e02fc8ad91651f16073c8a7515ba29e3cb445e8da11cb6013c01880730fa241c48188e6b16363d8c2c185d5076a3f9423a81c91ea605fc1458007039e3e2c78881491bf5453e7d28f2d117a368472d804f006201cc3e780bf16363d8c095811f1fc23bf48a782c1235617547e191231fc945562d08712a29f39ac063810d00d63f0a8a0c57f02c93cb645e8da107a63f941e88fe1079a3f4c46386b3078e3cb288bc07d032a02c485fc1090f81206e1c887a0844b16d401785d5009e1f443e79071017e224c0bf88af1e8246ac13d83570446089441f881b03f93d362cd91c09e1f00b41e891369cd73ab445e8da11e9a22f46d08ead1cee39ac7f28f0f1f162c6c7b185d5117a36840168e5b009e4504039912b114a3f0c85f8fd3222e16d40e08f52a17f231c45e90bf1b41450645e8da1118e0f647e98fc3217f179c2398bac9e1f2c6c7b188bd1b4200b472d804f118e3d0c40b912b00e6046409383d91dfa3f847e98fc30bce11ca58dd0bf1fca2c6c85f8f0f1fc944a63698288a17f22f46d090bf1f16396c46385e9009e3f0c036914b006216cc03987d1225640c445283b52252416c1ee8fe10d4e13842fe5129917a368401888c70bd23f0c036914b0b66396c02780730fa240c41d98407076a11d483885f11a163f4c2058dfb207e416c88483f921ae12c477e8119225205447565129917a368408c811f1d5a3e9400381af0516389a88dc6a71e75445635385fca21b16d4788510981061d32374c5b50dd1436631581eea17f231c11c85e91f860efc0369063878240fa7f3c5a10b221c4a75ac5b50ba21a5475a8f109e5700ac0278072918f3f9c4638fe50d223cac89588a522113cae85f8efd21b2418c6fd8fe7118e3f942e888bd1b423cac029804f1ec6396c7e1910d1fa61a4c243510d8bde22f46d084731fc204ac7d282df11753cae86c88bd1b42418c79550fd805601ca85fd0d9117a36848318dfb0056014403990631bf6231c7f287d1206242fc7828fd2a17f22f46d090bf22562294884868921f9442686c8fe7118e3f942e88f3aa1fb1f44818857f118e3f942d990d9117a36848318dfb005642e422e50f98056174434986e98dd201ca86cc8c71fca22f41e98da0a1af12b4254852ca0c7231c7f288bd1b420f4c83150b9880e0eca831c8c71fca42e47a985b51fce174486b9063225622948bb50d7917a3684026804f21da396a831d06321ab22f40398da0a17f04847f04711808a05248ac871108ea0a2c6d683b4a173418c45e8da1217e396c0278073217e396c7f388c71fca174489590b9114a3e2c34a8f3aa17f424c7e150b9917a368402788c71fca3f9c3e780bf035a3d8c1138f40a127019c8765079855603ba831c8bd0062368282fd031113e45da81ec06301713cd603f80650171231e4638fc29e57)) (q (ReplayFast.packedGroup 6 0x16328a7c3cd1e72330442c91230fae453c63e4acd87c633021f4c5c10a56147c3568623159a199c1f4841ea47f05f42e0896d0d5a188c56683e907de433c8a8c04b169306143334b338b821ae41f4861c959b004400985c1069214a4493c6ad0c4636fc30e45718f2619a20bec571185a3324493817d03f2325c0218049181e3194566812719892b360248c650086303c09d811918fa043c2588cc083030f1c1e98acd198d05f628f852b084a15c46168cc9081e249c19f834b042205f40218049181e31940c08951824a32fa0c0c18118ca0ab49208b308303319428f8529199a125491f417d8a3e14ac2128571185a332420785b7124e00a419f834b0422325c0c0804b02fa25441578797169233320becc97081e16dc0be880b03be41cc1d983c7159b41a46604951881e16dc09c800708ea0edc42c87c502f9060664b8139159a00a40208c6501b604e40c0880b20e62ccc1db45718ae225446744d0b925233fa4a8c571067e0d2c10889271a16306c02189510a3e14ac2128c3922a2479c1f08a1f081633d28a8c571124e342c60d80431946254461c8d0911aa201c41591511a061a54917902118ad45462b889271a16306c0218ca3187200a44a8804118e2453446a8eb9101611e48398cff1e7245064948cf49a1740842b88927005230e48a08ca30092492468183d30b6631c462b8f2b024e1f443e7912b19fe40c405f88a51e0a3d0c67a8cb71a164542925c3dd23cd342e2e98d0b19d212bc1ee88d6a49331c4093811919fe32348918ce8a2834924681914119d1492646a880b22560f4c79580731d6a315c0298d09128a090465b514191aa202c839912b229a3cac79c8c571ce233d25a3c12719fd2cce06e8acc90cf1acc22d408f80fa023a2b8c92712da15c419f834b0422219c295851f081e1094493896d0ae20cfc1a5821110ce07dc50f492982724502433c0290a560cfc28f83491806010c020842512a230a46128867186e2ccc923892924921dc40e98b47185e0ad41868b30a493309428f8529186a123c23c8b44a48f41ac6184b33984a30a419f851f069214a461e82bd092a2cca91dc5c30ee21872433c893101641cc4338f3d186630d41f58869a3ce30c22b8c96d124e00a491d8c310bce15c461b869f0b5e21a44a88c292492491c838905b113e0f1c1ee85fd186a138475c48698d3e179c0148049184a21a42f3905b07ba049c61a486987a616bc61988672062227c2fc81270ba640fc61a84af187d15c64b6923b1862179c493802920d630cc35189290b6e0f341d9885510d2113c82d83e30ae230d2924d23b18661a8c49380290272254461485b9248e201c41591cb04c1491e4a890cd185148ee19f834b042248ea922c2df19a148ee295851f084a07dc91d4f07989e3c1c657524387a23392920c13901b62b3286dd0db00e548fe23d8b44a47b04f47834b3388f60a5c5994829a0e220a291dc40f143d48e616f9120a46f04ec0928119193231e416f810ca463014c827522f84420972916c0c120e925b62928967868a1e8a4a8c951245a30e24a8c1f303ee328a4a7c94f0442087465c494f8a56149428f85291892087c83a4945827a0302493c33f06960844295851f124e3324616894f084a325c0fc840f1289253e6168cc90a5604ec28f813d02e6009c212840f11f9249e918833f06960844917813b027a249c0fa81f7185205cc01381f70a3e14ac2128c2b06960d1481082451846253c10e863b12cd253e615834b067e0d1428f8245184608743ca896c9297437c0394927867e0d2c108922f2462147c29584252042249a4a2c13b027a252c4a68026925310242078c32924f0d2c09d8345027a09144a28929004e253c4939237129524a64a8894d125248de057840f184548d63439233a0420912918c13b027a30e4918802702e6328c0f9833f0696084446f5231874a33a2917c13b027a05d401383a519d20e9461881f711c1251609d813d128a250c013522d83ea30a20acc10502b142ee2a7836f217548ae0458144a453191432885aaa43310e4299808b028a38ac90c52278b8e1232912c3750aae482c3ca86ed242d488e41c884ca44318a4296521f8a6e3e2a90ec2b32405486e1d3841ca43314cc8cf52178c9e190c2d552158dea1c1c2d552138b36163c38952118d5e463a907c3cd1ae148362a886fb2415233e29d86e70f16233c904520b86ea1e4a904c46509a211f2903d1090a5946962ab91a483fb0d4412981fca40b168438a52038b960642900c6170f0147fe1c891fd8e5209362b587a0849309341a1824883fb078c0fe51fb88ca21128fcc681232147de2e28190a3eb15a48c851f38a921e528f8c6e7053547b623780d2a3cb0da43ca51e384aa078c31c808b03f9477e1e288d705e1469e2b590a29d5b0e14339856507fa02bc7564efd86ba3bf437387f511a6469a8ecc7930f2a45562e391550ccd475e36a8402a3a30e0c08182d4a38b0b7c0349048a2ef1b5c8bb48258dfa0ada117c825045d470639587a0906f1ef441b82ce904b1ffc41251bb8b9617243cb51b983c609540fe51a78c7614fc3c551a586ea1e528cfc3fd0821467637e8792a32f171c8c7517982f607628b8c7350e72191e32986470b55418e2a483730ad20e3c3ca87a10f46192c83150d586e643528adc1830569452e231848ca237) (q (ReplayFast.packedGroup 6 0x102c5ec4c91832e012c3388487187a1aa467d4c3d99e233dc34a8cfa890f065c338804b1142121c8868eb5222a202c785912b0d523c3467b4487832e00043548c3d194a17442434c3d832e00040258c9f0ce222847868b87a2921f4256ec1970ce2012c0be8c91187a33e40c488a18be214ac292851f0a5241ec8a18eb500a6013c0288ceb195e313c64088a105be077a0c4c5f10a56147c20f83f519c605cc09d8139027a102c4d28add004e06240248b8701b631a267cc67102fa065c0258c91187a17c4295813b0272147c294813d074a33e46789115193e05cc013841f07f20124205848f18da2b7406e8bd6a22b450c75a8053009e3404659923d18a533e60be8197009619c46488c3d0be233e436350278b4219aa67dc3a519f6227c81890271e0a04642268c8299f7474c79d85cf0ba617ec6874cf98d123c2c1d2802b0c46179c78687d1225640c4452911502e6172481385ab1e0a3cec58d85d319f21b3c67d51159e0a0002813c13b027a05cc01380491e0a31aa786c02b1e5601cc0298051089a31ec91e8c429e1707cc8869143100e013c028882b04ba085c2268945188530f661a8c3318620e947328c290b6a00bc66687d1225640c483888a502fe39ac61581750d1217f439f828b185200bc2da833f0a3e0ed48e98f3b08ea1b9461d85cf0ba630f431183e901e619b2666c07300a23332732cc31074a04ec09e8173004e01246128119199b11346134c91809632444948ce4992305f435786890ce2012c09e8c91186a34042e88f3b114a44ac79580b918a532460be86af187f40841ee819706960cfc1a28349049628d44a785ef2096235c23984af05e606bc18c820b14e2094c50e46718096305c4948671187e17c43634671982630fc60e81970d2a012c60b8c03192219c460a4c9187ba408460e834b068a3014125822116cd30fe601804b182e065c3388c152496304a44cc525068a1e82338c6a71e0a40c444f8f3b0b9e174c6108c130bf712bc81f45d7895e22621f4cc3f1952450c75a8053009e343c65e923d18b9012e0cb875b009644ac4529114809717ec2eb804b206219c2025c0310b6604f442783b5227a11d40258c2f1e5602e4626404b80e6012c02981391976468c631404b824204ec09e8175035e3244634804b07d1324609c91c5000e0abc648474b827604e402480f08bf7175c6018c110bf6173c2e985d518423034170904b035e085c60581f30d4e3c2a2fdc0370b6604ec09c85fb20fa227c603903120e20ed489e88d508ea307c60582af009203da2ebc5b3027604e42eb85fb20fa227c81890710256300c603803711aa0ed489e8c0b08ea307c02482b301ed175e2eb8671913e44522ebc5d5027604f48189071109e04ac6018c13181a301c46a8175181601241f4c3a5004d0ab631190e0832f065c19f8139068a066e1d18162832f0ab41f48cc702763334087810d05820b7c1718cab199e065c1e785b30e96066c7328053113e303c81885d6832f14a42658525097e0e94667874b0baa126409d813d079e009c0b98c970b6a066c338805722de312c8b18196999b0ab463e8ccd09963c34002c13b0272147c29480f1000a03ba666c2ad18fa33340208f0d823a3192666cccd18f939962e9874b0bf533360908c0e8baf01044278c64855b0fa46638cc5055a0f2c4948cc2889b04ec258810e855b0fa46638f0d0b6600a46628c2d0a5604e428f82ad008601044948c9718ca330c20f8f05081621643e2817f01b601dc56e42ad87d2331c78685b30bae00a46628c2d181e409c0398e65197e1f448389031005246a4667876f22ea11340248c651636333436782ad0e2511360148139192e11340255175a06200a48ba51a9a25622942e987450bf5399689588a50fa240c42d98f05198639942e88ccb24963302813c13b00a601446608cab18fa17bc23984b1022e0bb466182df199e102c65f85d3204d175e786802907d2331c0be85ad0b92171c64b8ccd247e303c02583d3235211d41da88590fae1f147a38cbf00e6014c02885d6889b11340bf51a98272077c8d48006a47f333464b833f0a3e0d24294804118ca125415e847b052e2942786cf0d125233128c1c57f0a0d3c361f48cc702fa0d2c09d833f027a460c013817302ea165c2d2820b195617546618c2d0a56147c20f83cb090e1a2433343e9827604f41f48f0d004e460e1d28cc0a2a348ec3c94f0d82e60cfc1a5820b0b4a0fa4566817d0b823c3430c8667219e0f7c6604f0d82ea32ac0b98c97067e0d2c10585a50b8204ec09c83450a3e0d2478686b90cca18743c987730eca1bec37e8cbf05e2333c07b82c718ca0a4c4b74f0d82e60cfc1a5820b0b4a170478690cf0ccd453e37d87929e1b14941a286ad0f452b3609d813d2305187e2cc866a87d300a40be85c106960cfc1f48cc512da1ab4311861f181e010c020820b192e319433385bf08f2101c1db88590f8a074c7868cbe8c3f25b40be85c10c461ab41f4861f20d6330230fc071198a30b466190cf22a20f440148049192e3ce442c87d700e604ac0908053197e175e63e91c5195516360938c6487d30fa42f08cc087d300a4008801302fa30b41a5833f069214a491f80410092303c1058c9702de16fc1f48ccb159a453c66186b9166648ec3b587771b7e33346678cbf0c3e1b342eb8f470f8a) (ReplayFast.packedGroup 6 0x147c2948c3103e641ea025c34b0fb2012c0cb817d068a09145a487d3129e24744a18965221a202c8398f0492cb315410e8cb49287325410e8c46923b188c8cc47d396920d141a58245067e1f6410581390fa6250c48e808b219e25923e9c04b068a0d2c12280350a5604ec28f813d083e1f4c4da802696930d141a58245009600d40cb8c311856308c10e83a5027604f44da88e3004d26d6295851f083e28dc51c843700ee28d24baca8313d2022c50e481986960d145a447d9809600d4295813b0a3e04f40b98043083e009c3e9c3a51862102c47e404ba04232c46198035032e0d2c09d833f068a04f41228c51043a239447180270086082c00081f3142900d601a881919c62064618840b009620646094487867e147c30e848703a9096e2e0825a80970f34025425b8c461ab42ee86d10cc9012e40c8c31032e00ac67c88190a56149428f852920f63d6c0158197006a05f4025881919ce14ac28f841f036607246578cd100a601cc3e887cf0fa61f6405f882b011e413c0d98173027604f481686230d5a17748e18687030a060c10b802712ea096c4d2830b0c3626d2816c52b069614941a2851f0a5204f4123922c9eb740b43e780bf032e07cc01a817d009620646738f5b20ad43f68109074a0af07cc0f8852b0a3e326c20f91c319d6413c82ac1b3195d3d6e02588191eb6339a816c19703e6012c40c8ce721fa3d6e0298caf0366326a786ccd1024a31a275ac7d100e520660cb804b006a3ad460c8819027a04ec1d28175004e00a461b8cf319f232840248c6f035e049466c4cf9879a33e2785c6ed0db53ad640c81bd1d6933c61e883cd19e13ad601a906907c6399619f83450746147c29285810272059a44dcc6d0256319a40cc89b229a00d444d83a50a56147c40c841f1cc9206640c8c0d006a305444d819706960d141238c1d043e1a645b0cc15180614ac28f841f08162d8430c8b6a9967049c6594819832e00d444d83a50a56147c40c8c2b00a63ad420f803100e61f3c05f904f1cca30ea75ac819006a0f3461948199136453440c4e6582fa17041a5813b067e04f47324819832e00d444d817d0b820e94295834b02760cfc28f813d083e2064732c6230d5a199c105817320a936fe3768792903300ac1d2813b027a30f40b98027009236fc02980730fa21f3c81880bf209e33dc639840b103245ec6804dbf987a04f409d83a502e6009c0248cfb98c604640938c7b224632ca61ec02b187a32c464a8cf991aa40b479c4c3d8056014c03987d10f9e41c405f904f11aa329244dc0350096065c61b8c1919e632d4029802b08160f3403987d10f9e40c405f83b30b06226c0cc8c3d18a9333609d8139009241e2614d23919152d2612389448e971d2c4508a1b04aa29f2450c25304ae28a23a5ca15148209645194035806a25b2338cc11067e0d141d18697072a2d6a2e7cff90331121e3b98792806b065c0be86230d5e1d2c24385c12422101c33881b30b9e300c60581f311aa00d440387db011e48f460245cf82fa188c35785c10cca19c40d9906b0bba17ec2e783c724861b4619f851f22a117ee017802b1851173e0be85c12422101c31186af20d6177461885cf10b20ecc2df8c9b036617ea2e7c7d711423cac4a28c4e890f05f43a5804b032e30dc60c802b090e328446a85bf101644ac2e786d11e56014c62a923d1969173e1e391e719cd121e60c86af0c4617242438ccd0b9e179c2f48f5b196a01cc3e790211691333631186af0bf63334027923d18a933362e49211080e01cc3e89031076616ec6838c9118de206467e924b19cd3246024921c969302fc44d8c548e9705f4025834b067e082c3a586230b9205cc44c8ce70bca0e9481f87330b55260e2bf8166914f1abc8cd474b82fa0cfc1a5820b03661abc31186718bba17ee1a583452469121e1e391e718260f1c0b9833f068a0d2429483d119ce33942ee861d036607243b58dbf195e334417883a319de0b1c1ca89828097012c243858b878e479c1e98c12890f012c24384bb87a60f2c60a448780960f4c243804b078e065c6018c1d18161a540f9910d100e20ac9178c050312304a243c04b078e065c1e98c03183a1a542e883cf1826305c0c48c05027a04ec0b983a5004e0124603807d006e16cc43784bb20ba416c6108c09093217bc3a28055018a30342fb82cd0b150fa60458a1483130d2c1a2813d0182415c429404b832e012c33883e9090e17ec3a585fb0ce2065c025818907d2121c6488bd9114e1f5c8108b4899230e94292834507ba30fe43787a497b3474c6804473809e0144629847318852d260158f2b00e6314c028844d18851d2e015813b19d6474c2d9889f114a40c489583b500e611d402980510e9632bc6408c69021a049492245fb809606241f485fb02f92b7605f88ae914300ac7958073189e014c1208cae8bf7188c2e481730a4a0d144948ce5074a179c2d5903f0e661e82243ce6518690fa60c481970ce2012c2f883e91142121c88a8c9e890f0f7482681d887d330d4618924b187d06260cb86710096062461a8c330d5230c47328c290b6a00bc666912b114a17e42e785d30bf60fa20c4c487031214ac28f813d0276121c20f817d0b9205cc56e83a5004e2f643118b48987b085c4a24bd98a56147c243841f032e19c456e804b0be230f43548c9107f2))))) (q (q (q (ReplayFast.packedGroup 6 0x42467a88f30086012460d8c7119d22cf61ee8b4696570f1c03948f3821233d406c88f3124f306c1f08ce891e705cc06c810919ea04ec09e8ce9074a0f740138cff00d641b22e7c02b1e5601f40c6c0090f9d036606c909b19d206346648cb70b9e03641a5834500ce315c122821d1469063606c88f3031a306a479d05f19fe23cc0958cda91e704e489645cf81b2173c60d83d30062340c674806b191a23cc65185bf1656073c4934b2b81b2006c0058c01196e328c0358c8d00ce315c026834b067e3324106821d165630e403e8f110012200a595c0d9001604e409e809e91e703640358b2a8b9f03640c6c06119d103660848cf519f2340c06c83cf1a1503662e78c3919f2340c684902118ae01f42d980370a3e14ac212834b067e04e459e8c1b12ea27a44798213009206346388a4b01c203641da804f20c12cf6684851f0a56173c2128c39021233d41a5833f027214a44948041008633fc2478c71042611e456f8bd701162cf2684d021027604f467483a523ce009c62b8175196e0d2c1a28d09049e089c471505f8212450279ec9e3142e022c52645cf99f2340c0848cf5027216cc67491e71a12173c014803f008a306c63883d320be0ecc79e840719fe029479c857f08c209cc0b4505f8ba216cc82f45cf99f2340c67491e71a1217441d285b3027604e409e8acd013e3004013885303e232dc0b98c571946015c113803d0b9d437e7fc90cca05b00f47a2cf4f10b21f148664f3986960cfc09c813d01420294023820c99f3042467a906b19d1300609d813d02ea01b40134237807e0282084c4350a3e14ac20e8c0118ae08dc65181091872108c87881f1007e306c1e6804f100b16fc01e8805219930066008ce88b9f173c8664c01821230e421a8c011992108c09e806704c602da600c237021230e421a834b067e094410684238a5604e428f841d014908de0848c39008e10d428f852b083a43c2084c0890212315c2118c01046e32da211c423079a306a600cc010846306c0848c57011233e46818f39038a05f279cc063165707245954cf98846306c0158053170e01ca600c423183600ac0848c010266328c67c8d0307b216d479c8cb700a643e4039914322bd3ce60848c57011208de09e806502fa08dc05b4cf99946108c60d802b079a33e479c8cc910b206e43eb8cb700a601ca211c109205a315a084c4350a56147c0448423027604f40848c1b1e8a10a46848ce9074a179c030905b081601dc47d80269e8b10d4295851f0112108c2058a92821302240848f45006a426e0368ce8a0db04846464f45821200ac1e681ad1e563d146514109879a3cac86f807d009e32dc0848c8d00563cac3e887cf2062002410e8cc920da44746818f39038a328a836c02b058a336c0e78d030382328c35286e8821332dc015804f21363cac3e887cf206241b405f91ab05820422836c58320d9426e1ec83d719d2340c8918cfe821304ec674806b021902ce11385d9085202ca004c1710fba02fc0ca80b102120022374c3d90baa1ba283cc21d146d25160338944a0af16bc2fc40c180ca0302816c05b2041402e6618cf7209e32c27f7cc4f085233aa7adc429187530967f789f49823135c0828c86980704e40b14b618eea1e4a414c13902c90976414825c96573234493c11f19b5229e10f91c9209d21a62e0801900360d2429485dd124d15c601a8571180a1f6e0338c128ae3303c01a8c1300da303410e834501560d2c1228c03067e15c41088c1b03ee28522b8c571181e00d4609806d181a08741a280ab069609143ed86ad0d72307460a842914711f6e60985710bc2303c01a806d181a08741a280ab069609143ed83c707be466c60a8b610d3230723edc7db0ae2170460985e1181e00d40368c0d043a01ac604834501560d2c122804d067e18744348c1103921db418e820b18420b345954869843a30241628195102620ac8ca47db8ae2304c607803500da303410e806b18120d14055834b048a300c1a481f31816072460882ef058a28c22b8c0351826303c0368c0d043a0d14055834b048a300c0268139183217547a18813105615c460d87db239646c23edc6890d2a30742f3919a8ae307dc34f825c832f06f460841898bd2229a047c729097d012e09d8139005a17ec83c8c24806b012c01a808f07d605f403b852b06960cfc09c83450a3e14a40b1816508ae40e41d181c7000a0c9418f820b091e40b2047c035067e0d2c047820b030a01e2047c0351e06062401b8197006a012c2b888691eb616fc20388d5101641cc1db81f3100e1f6c04789292042137c6294f5b8a56149428f85291252327c1e78ca120d641ea434c13b0a5204f4494900b143a01040f9904318c2426c64f4189809606244a28c2310d226d67fe8a3490d324a461a83cf248e30da0c4c34b068a21a41258189186115c6025817d067e0d2c01a89b50086082c2b89211032e04ec09c83451252058c0b283a303a606ec18c8247021a25144a78f5b146940b68ec86689eb700d467285250a523d6c2f584c3212115c60be804b0a4a0d142b886af0f453d6e025905b0afe33922b8c17d0b8e0cfc1a58035136a010c105851f0ae1339667383cf19c92d262ca8597004d26d603c8034809700d4025833f02720d140dd819a919f30cc0f980008fb3037c467404ba042012a3e9c52b0a4a) (ReplayFast.packedGroup 6 0x12c09d813d08e632840b98047004d11ce0258051026632d4029803100e61f4483890310b7e097c1da817f008a037c63740518266012c67383a518020114637812508e633640288c2888e704cc0258ce7074a30040238ca10b7e00c409c8073100a1f440f890310766101c052425f8b7e00c409c813d00e620143e881f1206242e40534133806204cc259804b01b211cc12f800b009a019c5a38cc30fae32c212fc473026612cc06c825f0bde32c402985fb0dd240843ebcc51129622ba374c0d90bdf0d2c1a285ee8bf703641a58345198617be9198adc84bf11cc2d98133009601c412f8cc30bae011c0ec45d7968e036212fd021129e097c02780730f9e44ac05f88a51e822e1a12fcc4904be014c4624473809612cc1d28c01008e011403685b302660364449847318ca318463591d3083631cc311923d0d5e3104027880503e2249a239c4b3009616cc09984730fa240c483883b500da0e9460080470b662102239c5ef00da04f403981270172013c2398c5084bf14ac292851f0a5243f2099c4b3009600c42fd800b008a011c09986e90d521f5c91e85b31126474c79d85fd194a31cc2e9873f024a343c66e82e121ea085c2eb885510b220ac3e2825f20de05fa2ebd1d31636213c68685d717b1224e005889f114a40c4838912b076a01cc028884118be48e4226889a90831a4c91b47d78d52002c02380451082216481887d7113e01cc79d804f00a2174c6218c5d05da4482420c5b30d520ed442087d1113e01cc2fe804f00a21384621844d18a521062d983b520e22104452912b00e6013c62386931881210683885b3076a11d406c8f3b0bfa174c39f884118c231dc0bf828b0dca31d42e390f690833cec2e991d320e216cc1da83a501b22c6c3498ca51952329c31186cf0b8e4382374c04b006217ec0058047008a325c2d98c6521da312c02780730fa240c483883b50d27037c0bf4225a1da312a099c04b0bf601140058031096604cc039805300a2318c63d844d196504ce02585fb008e011400880310966022489588a512ca08940298132844b44ac45287d120620e9406c8cab170e318c35486230bce2c6c79d8cbb0ba6171c65e86cf0b5504ce2da87d120e205fc4498357225622943e780bf026639ac3748f4117fe1a4c0f182251081259664b8c950b661aa42ea85f88bf700c425983a5180217ec2038965185601cc3e89031218d30ae09d813d009a014c01381731929259625983a5180201c48bc45fba1e2012a259c04b0bf600c403880d9027204f46158c5701422d1c04f8c3303e2082442c8965096530ce2038c3298af30ac62d87d100e6013462b4c5b81b214ac09c85250a3e14a409e903120e2431c20380a703e2082462d4c598412027a615c00b18d230ac2038c59206230ca634c047001614ac292851f0a5207c462c907118b7224c83d4c599d6a315e09e8053009e3c1a615c139014925963e288928bf7012c09d81390bf633040188ceb23a616cc44f88a5206244ac1da807308ea01340288c81021a0b7c668812522ae31a22fdccc1195e33ac0299050809725b402589650bf630ac06c8623006a018c032804b009a339c6188caf190200ac03987cf017e3d0489a8217021233ba615c0d90c4600d42fd806300ca012c0268c57185600d42fd80650032006c03880d90b5617240ec4c5781b21abc2f28ce7186232bc6408ce319de00ac1ec894b226930ae01a804d009617ec03280630d1203643578ce7186232bc6408ce300560f6403987cf225602fc45291350bfa33bc3a886cf19d917ee02585fb1856339a61cc33f0a3e226607988989857313c6608c3101b20f4c79587cf017e3d0c657912b114a00d461c86230bd230ac6608ce30d5217f40d7875d19a130e66188c4f19d60f4c795912b114a474a617c11f185d30ce2d983b298571abc60dc1a10d0d17ee0258035009a17ec4b280730fa241c46738cc10fa6224c64d496587a6339a025c03500e201b402581d88b9f17648278199044e312a025c345006a019c1a5806d048a01ac026800b00e203640ee85cf15ba012c6658cab1896331c61683d31e4d012e4b2804b18b231548288c488097012c3e7912b017e22945c388af204a34125c3ccb523a632e256ec6230bce1abc343496587a625922e7c071006a01b40ee834500ce0d2c122806b170e173c03884bb12cb322c666811918dd173e033806b00da013456e8c371916315465a89650b9d2b76005804d00da01ac033818d1836253c4fd8a3514720ee451e8add020a310a56ec04b08521f3c56e8cb8831b31446418c331962012c015807d043a063260dc01901b2188c2e4801b0bce16ac033806b00da01343548c1b1892310c61185d5005601cc3e7912b017e229489a85f918ba16c43678c5a983701b4026800b00961f443e79031017e3d0c7828c2a809701cc795804a970f00d40338c4b198e30b466183d9170e3caa5ebc6b117ad2dce09c813d16e52f5e2f4823923352dce102809e9693047466a4b47883643c2575cb7315d52cf609d813d1691249e19f851f0cd2199c2e3879282fb04ec09e85a30b4a009a084c5e50d0d036606c810919ea05f449348f3808203c20becce911e6328c2df803d01b20f1c0848cf502720f7467f8b3d18e204840958c8d19b6058c0358711074205f259ec10919ea2cf406c48f381b2)) (q (ReplayFast.packedGroup 6 0x1b440de83a307ae068422690e30e9511361e3846087af00d40be86630836215212fc0d9009600ac0329243078e1704038825f0d5a177417c825b0c3a113401a425f805601949218caf016633ac10f806506960d141238929031b02f451c80739fde338a032c02b078e02cc0c0804b01b20d2c29283450a520e942f08c0100ca00d40358067048a1a644a78073223228e40c6825f098611cc67b83d71a0111ce1a2834b048a0d2423982ef146212cc2148c83058a334a259cc43058a3132239c1c90eda438c5218a15119e139c2148c5284bf14941a284af0f4906366588c49085232e2039c04b0056019401a806b01b217042f083c70d721874292852900e606343b684c3223106361e88c87023e3352039c33f068a1ddc1d181391305019684980d9074a0604600804b06960d141228699074a0d1401583c70a4a019461f8cf080cb03640c08b46805702cc0c080d900960d2c09d8345027a00ac35c803100ca0e9460083df1ce2091456e894f12c62d9c013804d00d62d1c1a2834b048a253c4b080730fa21f3c05f87dd0d2e14ac292851f0a5230ec65c9075222e323a032c0d90096060401580310d7202cc2e085d7006a006c00c804d00e61f443e79031017e06340328caf209e33ac31185dd0d0e163410b8663096606620c6c5250a3e14ac29480d90096060401585d7186202cc0188035009a01cc3e8907111aa41ec3e780bf08e633ac2e7905480570604025802b031a16ec0d98c9b04be013402790ed189d16ee059818d19c600ac0c080d90096170419f8139068a04f46578053100a05cc10481c9014e00c4668840700e61f443e79031017e0ecc82790e90b7633ac6778ced0c461ab42ee86cf0d560e542d583a3133520160c68caf00a600ac0c0825f193519de1a5834521910636015867721da0e940c08c01031a014c0278c48831b0d141d2818118020d2c12280b3027a04ec33b802702e605f4015804b01b21784881818c8cef00ac02580d9074a060460080b3069604e41a2813d009a019c1228699129e063410480a7080e00c403987d10f9e40c405f88ab0766402c2c18199189232e42c286ab085219da34cc5e12341063634c818d22d6402a34cc139027a3294017880500e607c43e880a72062404a0c6c139027a1a640c681f1014e101c449916b209d224e64a802f21b63d3a0c6c8a7100a3252015c0b303020364025834b068a00d400d818d219e00ac60080671132091487191c3129e30f451c8f5b184500ae0c080b3006a0634867804d0032006c06c804b0b8230c401580730f9e02fc44d8065195e413c67586230d5a1774449489b86960d14627847319d63fbc1258dfe913306040598035031a433c026801b00960d2c1a28c0100d6019c122803100e61f440e48899185e309a44cc349068a0bbc44c8c7b1892102c03e88f9140a42fc53048999136047c44c8c429137313444cc40b20f10636026801b19c6300403580671906063408f8cd291271634331484f827204f462c47118036439a2c6c623187111ce2ee86230d5a0d2c1a290c90bba1ab43118c1b00690be600c801b0b82188c35685dd0b5618742928345215902ce0598cc0844b036409c813d0142027c20381f10412325c2df8f4481670be405983d1198902ce17c83c7044a019c625806b18fa0e940c08c011956014c02585e101b204ec09c8869199611cc616807d023202cc6328cc301e22ccc277911888e70e9460085e100e204e409e83cd1986106c59980a7089b1ddc10481d485f308940338c4b074a06046008cab0096036417c8cc507c621a466580311e510be6112806b08e508961d281811802012c2f080d9027604f401a802702fa00c411282f9198a1134239c12118f911366628173192e16fc01a844d197e38bc3888c64889b3314002858c85f332ac1a283492116448c1f18ccf05f231f41668984844b17041e383cd07a2330c66286b908361b443314181801611340c0800b006a01142268c65009608940de8950844b1134660800b006a00a402580d9195611cc6658f29044911ce2f0800b0fae00d2226c00b006a0114025844d08e606f4786446190aa1ae420d857f08c111ce239844d195d11ce226800b006a036402585c1109e224c31186ad0bba11cc3118011002630e2449c02900a601cc3e780bf209e33aa427c00b006a0f1c4278855879a338a427c6b90836116a226c00b006a012c03880d9089a064c099917b00a61784023804500520364678884f18c201cc40287d10f9e07c481880bf1e9e413c20391c318e5213e6788053008e00a406c80730fa21f3c81880bf209e213c78783b3193e3404203880503e2470a427c04701b216fc65287d78022004c2e0833f0a3e188c356889908e7198c04d8664889b012c22684730fae06f4093812519a9210606f80dd13c51f5e025800b006a1134022847318da04ac0de8c668dd3101c0f880a48bf7002c8344473801645ea226c04b001600d40228cfa826717840058035008e170409d85250a521ae41ef90810c3a07543b6831d0eee043426140518eee0752025c05107a6014402580d9079a33cc5a383d119fa339c005804518de04642268c8a80a304cc673813300a232d4029804b198e00c406c8139027a11cc005806704be31540398ca10fa21f3c1049031017e029c8b284b3880e42a2239c3a50266) (q (ReplayFast.packedGroup 6 0x17240c040b3854a02ca2c5c36923e514a62ab920a80db01b446b44bb8716428c89887a083470e4434281a3203512ce2a0922a890f1504897922a834b069402d81d888f314ec06e8361028511ce0cf910a88c31c943979228822b15a408a444d8a8e11542c0442982063fb2213cc350a590f76850815a87af158c082815a87ab09b480a83a287730e346a943b587fa14e428b42f98dfa1e4216ac36b1ec63fda169c54302890b0e33080f884bf15b40b5422587221a043cf41998aca1e843ce83790cde3f0c0ae41978e4e1aea0c4c33306f606241cb418d86f6094c0f18397066e062616182288303011c104819082fb0b5419782d282670e4405e40b3819244a2039c105020e2bea028c29702fd012e13a81628057454c0cc40298bbe1e92002c0d906960d14015804b00a2303c60b8073180a00a460a80b3182617841e48133181a091410e817d000a2d8a0bec42923423072002c02b00a2303c0398c050266303410e83450696091460983a50166012c09d8349027a060400281730392009c03583b918120bbc57540058056012c028834500e60d2c0998245181e3014606821d030205f400281d482fb305c28f852902f906066078c05181a08741a2834b048a15c460b851f0a5201140becc07091e11e45b84133809600ac0288c1700523054059857118260f241d28c01036601146058c071c5e065a059c0510056304c025802b00a2305c0148c1518320f546078073180a0e940598c01084e3032059cc17182a30641ea8c0f00160fe4213904d181900a6039804b0056014460b857101b20d2c09c8345083602cc0998245049605f460c8c13074a30040148045008e162c6038c0b014a11e40f88eb882fb02cc015805120d6304a099c073005601442b880d9026605f435c85e303021f5c5a34181837a30146078c1d044219c20bec133005601440258c17181e15c460c817d183a1a542e88c13074a30040228c07079e42da0bec13303120362099c0b3005601440398c050096305c06c8c0d00ae304c60685710836303c2f78c1d02fa30641ef813282fb16cc1e788c482670e9409d813d0b82178435c813302fa009c3318173090d02ce028802b0ae203640058b4680e700ac02887db00560144876857080a3113406c813b027a060401a8b4700a205d401383a5037e01ca028c181006a43b40c08035089a03644278051078e089409e834b02760d1412280b31286238c4728026816701441e3844d030202cc01a418180ea0146028803500c233040258051006a0d1402f834b00b609140c6818100c21494294805d098233945448c7b043a310a0c6c0610a4a14a402e84c1146a28f460889fa8303014401a80d905f206340e58180831b01846604181806a018402d834500be0d2c122894f0fa61182028c44d009603642928529168e213c0288acd00c2017c02d805d0982000c0598ce50bba063466040b3827a04e404f81f121e2101c12d4051889a01440c0807880e743c406c813d0272027c32681f1080e213c059804b19ca08940398ca104b716fc8164181889a43c406c813d0272027c326884f01662d1c025806100be016c6728677031a0892028c04b01b211345a381d31cc9012e028804b00c20f9412d405180960e9401580d9027215c46078051078e0f741f18c1518321aa42d98181180200a40228047180e302c1eb8c1f0b8e097c44f91d30bf230742e9862321c21b3c610425fa06241c486386e9033506061f18c19181e0f7460a86a9078e30342ea84271e76301444e8067017e06042f38945207e085c258819900b230220c0c067103101460c0802b01b2012c0288c19125212ea028c571074a17042f085fb180202cc42780510c3906060158571009603640c08c19212617ec6028929182a303c1d2834b02760d1409e8c01181a091410e8963004e21a460e842916c50606015857112523054607804b0be21aa40c085b300160ed444f91d30bf230742e98f2f095e30820c0c02b0ae20e9406c8c010301012e025825e876b41c481885b30052011402383b5180e1a4c6054181909e0762025c18104b624a4025818106960d1402f805b048a338c62783cb1369012e0258ce684b746b401a41818096060412f83eb089a096c673444d801600fc01a425b889a036409c813d18b2096a226c25b078e03641a581390a4a0d14294813d013e02840f884070c9a0894039805f00b601740c682450212132400185b5205901ce09c813d0142101c04f81f102762b3403980270b6640b400086a9122101ce8108072844b325c01e822480e705d433b807311fd0f5e58d82971b5906060158c130302096e03a80348303036401f80b2809700ac02583ef1825012e06c85c10a4a0d1402581810bc618743b587a08303012c06c85c10302177417c825b0c3a00d41048777235a07520c0c04b06960d141238cc10302097c02d894f07ae1134230c34b067e28540e5820a889b072c51c8a41146a10fc49488ce87af03640c0800b1982097c5a3805b031b253c1a58345048e063212fc02b1825066e01e85bf219906060158180809700ac0258181806a46b4609404b81b2002c02580b3827204f404f80658cb20282025c02b0ae20d1419f813903a6066a015c0d9009600ac03280b30d722152059c0d9030200ac032804b2486097c2f183c70166170419f83450366) (ReplayFast.packedGroup 6 0x206429640b78e22008405b4f358cba1be43c84f2b9e321d6c78d40cd819a3ca636b82889e4f09ec64fc383193d3c462a7848c91630dc44584f0f8e62043a786c36919b70e1c66d4f0784f6323275cc36906653ad6236852c9d5f1c8c23684be9cd731c48d64e6584320b3a71ac0df241138ce3fd883915b938be0f183570f7938b632c872e95bb09ec17f8adc9c1b0d6c3c54dff905e0a6a6f0c2ff053537360068e329b7f025c0a94dad8da61f5a04dc1850135354e1b98dbe9a1f0bf442a4d0d86e60d32685c31d05e134260c3820e9a0b0ffc084488985fa2222681c18703ad340610586230b92198a646c359191a328a67fc01f003202da05dc01d002e02ea669c72919a533ee17f82d099f31fb42fd4cf7a05617ea14cc34d02f609e41ac80db053217ea04dc09b041533d61c58ccc995f0d64651902b195d33c636c846f051133be131819f071a406a626cc4d03a933b6143834c99d7169c012828899d3007400780a099cf00740504ce586ca333a161c3730585338e8088ca299bb05cc0ba81d699b70c6c1d143338a9e453a115c33304f208aa646c0e11919335613783651989334e277913899a3007c008809e9993154c6644cb983ae32e40ee4ccf871209a4666c3250745332e1b487929993196c663c6f90f1d19061c78640816b154c07c87930c92196c05a4cc5870e330618c83a292c31bec3c744b3a37225842594cbf8c36077265ec3b9068e11ca65dcc490fdd32e6021920284570bc40c9822a996f13ec3c14cb5a36e36ba659c19303b132c61bf839686630a143778468846708cc17442318c6242c2116c231066208b2653c5c5041d22266538888995f03848f84cab8dfe1bbc3eb4ca98a8617ea653d223072d329637f878299470d6429e80e10285328602080ee8da30e0c36842998fde20c414c4c9f8216158c168911b02b5326e1369046991f170c3874c8da0560a6a645c6ff0b55234e2a1836111a60b4a63ec01f0022028263bc047008a0ad23ebc6830fad31d66ef875b1bc131ce00580f098e3005400580a298df0e248174c6b8042004c04f40ed81da410a634d12100f1319689090ca963b0dec1cb4927924e041c0818b1c98c316842cc873c98bb17b439e4c5b9eda3c4c0fc8dcc98b3092c79a824698af016c876423d847a442a62ac54d0919314e2cc8664979f0d8c823496586de46723edc7db12ca2f3a628c54d20ed0a3e38d828e989f11bc2964c4d8c3601e2625c7fb18931fa40964c47871e4702620c2b50b960ae261fc6170ef5044e0358112987b078c6174c078ac613446034c3b8a7e18d43c543378ffe0cda61cc1d703be017c82548af915e0d3261ac4ef1fe930ce30a87829863153420e4c2f8ce608ba616c275185130ae30b86c891a71fd44694c2987160e8a5b8c67916e100a62ee8028984f1c6c23283dd8ac60f72611c1e504c60832610c53d01ba050a60fc05b00be09125e6c36b04de0c7c1d18183063e09bc1b58bcc983b0dac2ab8529234a0abc15191cd02a5306e06e920898230e2413283a2981b0d8480042c99c6a0b247064c0b88da1c8c37888f8980f11941ee4c058ad64642469c8d30f150196032820a980301740864bfb8a8611e406e8bfa97ff100c2964bfb90ea48225fcc8350fd52fde02e8112831f063c16a4bd990ae1f9a16bd11b05ad2f361a08343056a3abc807468b9f023df43458f7e9797077c0eb805f21e9209e02f882685970e441654baf812e082a5b1c4d120112b7608182d0916b02745b147d98aa21f623edc7db15b91bae45a86ea970f0d1c15e46418e761e9231fc36f1599161632085850c7d2dc63228f3696c7060c138820e968f1a1484a42cb8d0a1a0c1654b338e56444c3c94b1b8dfa14a257bc65723492bae80680f295bb2fec3da8bf8959b195407c4a898c361e0a4f1c51b0a4e10924e4c179119d271e1a082b4904307a41a64229826e3fc44108229107d07ee31b81e303f522c604e88b0930b185c138818303ad260e09d827f200525965e587a71799258e0fe8961903e1fc20c6c7fd1fe21ffc41188490319053e0a7809d240d235e38682b881d303940748026918b0e3c13e861511ae1c5c39588c5078219e433e82f105e61c448708025021d2546318841c929f159485a494b8b1e46ca4a2c045238d250e0c182ba92530d1c19e834b1155249e5d7810515ed23e614086da91cb271c4e485aa91af0a043789098919f09fc01348c58e021dea165c36b2006406414085aa845f1b2c1c2822e845308a41658156916315540a947d38e721f4a457c3ff080207ba455d0191c5a0d32452c19302f9226e30a86c691330a041a648938b26163c39e486f9152201a14fc36b053d21a603488b090ab3fcc1cb484f9ff205fa40cc6d50b55201620d845c8fbb0fe41f88061207d0a7e106829f06991f6e3d587af17ed1f6607581528faf1a142d547d38e6a16aa397c371013a0842392c6831e6d1ba64248396876b20041da46d182161aee2b1815a8d331c9439785aa8d271a4c34c46a98306077a34cc26b0d851a4e33d867f0b550f561c483d48cef175482b467186ba4862028c5bd00a119861ad87d882b3158c0ac45fb86b23e2a2f7c36b1fed018e031810e8baf00ec89b45cf80ae45920d1c263034516ee1ae84b285f30dbc17c42d386c20b4a2dac3d1230116361d2886e8303)))) (q (q (ReplayFast.packedGroup 6 0x446e88d89db0f6244144cf511b8f521edc4d19105863e376e1b18c289b8337046ed48c1807a230287bc4e3207543362ca80131a3233d41b18190a0770e946be4f1187523c427fccc13078e3fe422f8dda9ff30f1c7fc408f8ad6023a7fccdc11826117a6ebc3cf1afd304e6eb8dc1074a3fe46098dca9ff3375c6e083a52486372a6f5c41b040a028a6ebcdd71bb6372e1d383a91b95376e1d28d7d079a0e947d34dd7874a490c60b4dd584ea33326e7c5472435372e2be8dc98aee14b26e0c3d1074a37026e3c3d31af537061e48d7a970f0dac0c18b87201d346e13e836b22b534661b2826f19e9345e00d801300f1344e1d284570c320fc2047c3a50752023a688c0d518192fae2bd89b18ad240324d4c5950b4e1c3c4d48071074a0f445f58fb921ee1d544ed49a9936226a43d489ae996b15a42264c378bca1ac48cd45f59e0a0f2c2fa48a78b1e166433348838b7236f233fc795234a15240b346778a92332a2c2c0530b09175e2328883241116be48c863511f9109e20784268b0b1a3c4534063a13a018a2bcc7890b0915c62588bac83633fe40cd402b88ae115435980a50cee00ac68d91e91bd100ae33b8455014a1abc35b84570d1219fc01585711a3a16bc68b85e723ce44ec88c80151a261d3468885790eb63462015c455014a1abc22b868923d206c40158deb0b5e029461b805b0afe37242ea85f9113e40c46f385d7196936f60fa90cc805706c422b91e908aa029433b867f0d5e30dc0154dab802a1012015c455014a1a240158dcb207636aa015c6890b5e37246d38057043a00aa0d8c45723d2115405286770cfe1abc61b81b11bd6446c6de4c37879e30da6d7c1f51b8130de2bf8de68cff1adc22b8d1523d2373a33bc455014a1acc35786b70d12376c33f8dd51b8e375c1e98053220a19da33fc455014a1acc22b867f1b5e179c8f39119002a1d341e98c370af20f446f945798af2435a6d7cde90afe0f6c6f3467f9bb601c422a80a50d661abc35b8457086a23d447b8a1d150a2a0c4f483fd223a18ec54885490f2a162c3c78339067a0dbc5388a4b04a628d40ec867b0cfe091464890ab1c4e36bc0708a86a23b150420888610fea16ea6edc455014a1acc35786b708ae44ec88e8dcf1bd615fc6f383db225604ac6ed512b943a06bc0fa8dbca23b44ec6f4511b83ea2872688c5d50bee227405f85cf1a22389c68b5117a22e2b1c31d8a9aa22f18e431b8a9ea22b17742f481d885bb1d9416e402b8baa00aa886c37f069e09ec1cb82231091441e06e8cbb184130f60578c3ca2070dbc2a4919ca1fb0e2c3d050f9820642d417f8c4a918316fc46044b989723e92398c731021943de7da87891f7143a614b8e8497d73e3c1e88d7096972d2c31d8beaa1cf159c7f44fd19f8e11dc7e848c191820eda639c01718e5438e1b2838b214e0e8c1328686a1b70d0c1d14141828221942b950d98a62156c8b99208a19f152c0a94ff58a8a13ac7fa50c9981a462c0ad50bf8bf6462c1eb507986d22b32437c5370a6227bc83c886f13e642fc4fa8eb90f72279a863c3910f3d42fe29b886f0f6627ca85cc5e1223121be29b90790a6227bc437865512c227d429791e50f6e279a79bc6491e6d42de0578fc2985f02bc61750b189e605920a1c3590285231618b88c4930b0c8c4c24f3586e63cd2392c1ed0e49014601c8050a15b0d6490f405586960014318833f0421002602a8008890f0d74243509b80d6477a7c0c36d01d2272415e4ced827633b20c7c5c3031d3d56258909a9b230f2c6c84e37844238dc72b821f1c7d08861108f811ea942a600e80f0a1430dfc1eb5055a0aa27ea84dc06b0785424e00a800b013d422e83b8d7ca103007400780a2a0eb05cc83a507b8aae1e5a83cc5350a6e27da3ecc36d0fb121be29b853313d5110e47e844311ed18f6437863ca0ef0f4c7d9507582ee0832837c631000941b62998531152941860fa81f31bdd2ffe2e3913f0cd509fe13f8bfea04f164c8134bff85022ffa20ec5550839417e82f89f8a08705cc821505f93ba16ec502505784a628d230fc58f0c3d034e08880d2a0ab28c43688a3ca0a31c2c15b4e218a6a14cc54f448589ca388223fc48508fd41362078f98a08f2efc59d85bb15b5410e0ba81d4a07f0d0419c82bca05f1fdc0ad47e184fa1f82812d025140140b67f890b4919f0db409c9019119e0d327b0c4db15590886110821d1ec13e061138f80a057166c2c7870ca04b27e412989fa9ba7374c0fc8f18a043357c6b281251d01405615c86cf11af310446b50139d8e359408c8e809abf3da46af81271cf940461a883551459322e1838a5c84470e1409b82228ddf1bbc645500b8b4e165438949618a9e2582259c08b0c7212ca804c38507ad400e2949197234940062e386669fef153c85587929fdf04b43f287e7106a1fb4168832b18413fb626c8f8b820a312c1eb4c8d8dca3232111cff1106a20fc0ab8223059d3d8e38c866f0f393d6e2e085c70ef536b609c8f5a99830d9c6604ceb99d636b27adc55715d538ce1c18e329e9f0c1c0974f458b961c3a722cf451c8a1d6c7214f458ebe441a67fc319063e0a2205bccff016e16aa7a1c5c903213d0630387809e770d9c67a4baf803a0a0c86c4185830a2eba173c551091d033617380cc91130dec4444819801a002c05c4711a01a) (ReplayFast.packedGroup 6 0x24442208900822f15b40b5856d02ca24b41c58231022e24f43cf87670a521eb44a0492d86ce08c42d1859d199e1a1a11cc5a30b3a1cac38b831b19b60bd411c8686822f0e2c8fe893909a6009400d810f046224f40478933022e041c498872b2051045e01280130f5a250458d8117125a03d449b80df1cc526463dc89a2930340341a2833f0f421d9c3c94935874a24566e38fa891fb037c2989208846345a411848e1815e384a2a6c54d0d95236e30c807890cb14d429989b68fef15742af89348ceb26ec4ca8981138225042ae845381be43e2118c2310ada23c4229891903660592330c57310ca42b2229c9151202114c47e82751a323cec470867511b515363fb857288a71984229854d11d225ae1b188f68cc3006c009807904ea0c9430b90cd03bd153600983a700421984618854d0cb2107c04f894d86ce23de13a8cf48cc30a2c3c38595004a004c2d3871501ea241406f86e71d3908c61d28435129a25ac4789079071624644c891fd1202242421e88f70c2a0fc427d890504ea08c43304991a0f2261e48c89158f5224522aac1390aaa40324bdc385217d25ce19083a292d72534478907904ea23a41b18cf5223525364a688fc92b70c4c6ed494d8872240244ac0db0259203636583fd015e10e47e144f5871209a41d1831f12e624f44c889d312f63c442b589c487e712240a943a9836624341d484f512220fcc40687b312d5203601085a3058607bc1ba81390b2a009400985a710190fce1d482c309ea00842d181ef06ea04e42ca80250026169c1f9880d96360644144834d064a0e6c44a43f383660ea4161890d12220fcc3d9895a87e706cc4868911101a06cc486891104aa30f41f9493f87160d3227ac5290366469448683a906ea331418c83870272155c161893f0026009401085a303de0d3413e8eb901ea054c20d84f50b2a06441d2894d03b60fd41728781078213fa4a6c7710c36253227ac3a5004a006c0098079036e07441f8876709ea043c17a493f84a224fa4b4c973122124fe4b4893f122125ce3d98914927f1ecc4ad893f187a26e24b4c96b0f6625a2406c7b3127d0fce3d989b8875306cc8d285290aae0dd409c85a30b2a00942d3866704de0fcc0a98203041220341d48cdb05120d341cc8895803616748258013189a30e21d4c59d0b2a006c1d4900b091e22541d18387209630e40ea83ef0c39225601285a7073233fc1a6480da34a0dd42ab8153041204e424b83991839125e4e383a287e706cc8d285a30b2a199c137852906ea0e940a48497101a0fcc22e8c1307e10fce1d2845d07e520362ca80250b4e122444a880d1399125e24b8528836709d429491a50cae0dd42ab8ff902a63244486859d0366326c1d18387092e186461c4497804a004c47b808f0912125c58d80f4836714a48d2865706ea155c7fc815320f237bc09c802500260e6415780f5066633142ca85a7112a023c15780d50ab2168c1d2802101660d340f789730c320fc41fb9211036606ec1244973930e25cc49989af09ca43e2896c655234944ae35f845ea23b0dcc32b87909fc30dcc7f04875994621d423e50f7a142041462550e383c608be057822ea1b710ec8cf50d18cae479283bc3691851413e0778492a0770e2c8fe43b58aca04dc23283b521413fe6009802120f22bdc05142e787520b9a7e8c37502a5372e1b18dca9f6f48ec0ed4f1184f60c0438d8c9e9bdf04e42ab900c9b9709f418982b89a2709f4189838705dd250e30a86c890570c8c4a146758c7619c20a0c0dd028116be4a68d13011e37bc33a85af0a9220ac2d185951b960cfc6e087950cce098c48e896c9b97372c6f7c8ad0b5d370600d801321e200d2609c1d30396273686d820a938710ec47e49b38b16058a2d7c911011e168c2ca89b30cea372c33185af01b126ce2d185950ad216042a386630a8a24444d4882b0b3a004c2d380211232240446d8905014223f42d7843b1bde3f443d7808b0e1a1dcc47890e311c126a609c854b136120ae1d2894d07e220ac46d81391b9520ae1d2894d07e215f41fb882b08a2168c2ca801b004204fc11b89a91b960cfc01a87950cce09bc0b149a9874a25341f88dcb074a25341f8845110560fdc010813f046e24642d185950cc6006c19f834b006a036440981c30425255e2b384be929b023c47b48ad8a92421a415c3a508ae0fc2409c813136618ec4ab48138c6a18dc4a6467588a223da31ec567098118861c490d084c307d40cd41b38036008405c408f811e0f1c68b41b183e637d2047c9c3074a023c4c68dc11ff21ae435f86b31e2206c481d81b30d120e947ac8fb51f6e014c10f85d9209e188440988ad0ce906c66e083a5011e26347fc86bf1e221ae434489c3005e06c40de89cd072a18f42df8fb503ea05fc403882b04c106c60478dc1074a26347fc86bf1e221acc35c89c3074a3d647da8fb700a607d40d8904e8c7b0a2c6e083a5011e26347fc86bf1e22185c35986b90d12270c60983c705f626a47da8fb70f0e188431e503b93860e947984f1193860e947b84dbd8206041c49c49cd93860e947c749c387a2023a4c6c3d120ed24ee2b5852c8c7b16dc01e81f50c7a36f208bc6fb1e21023e7fc8dc118260e9487b903b139a023c6be83a5022e1acc6eb411793860e94012801b0e2e24ec4c681170216350a81dc4e72075)) (q (ReplayFast.packedGroup 6 0x25043d14969a16e1b2a43ac53d01c221d24b3c105180d257e017805321be46aa4a8c7930a32147c3d09019032d004e03f8045002525261b98d531e6a1e54325859c928317943ca862301e524f639581149273019c82e49358c46179c2ce49338666258419d833921321e7c33e88649263185c363492d88ca156c24f414b8ace052a158c55f205e15ca103c047040e0ac490149298fc21cf245ec62501061012009c013117924660098f809223004c4e448cf8026233a486c0131fed03a600980e88ddf004c37740b5802602d23ebc0130fad24260098caa8597004c16548ab802622aa482c01312511f4e00987d291db004c8b841978026065a230c01308c10ab600982ac8c8f004c323469380261a4a34cc0130d3112ee00984ba9117004c91248658026485a3fbc013245119d600992148beb004c83144c78026131a2d7c01321d516ae00990e08b4f004c85545a38026222a079c01301e5167600985aa804f004c013449786c6125a2cad05b0b3210122aac56b0e521e72282c0c723b913ee27d8505166218d459a45058c7618dc5c644fb971e2cdc31c8b9489eb119c275848c88870d1c19e82b4846b004c2e482ac822f003c88f40218042103c2048dec80433f1c2058df480270084009890c804316bc2bd8575022d004e0098020822f08d44b389b08043045c01043a98ad21e721d3c5b30be90e962448528846342ec28040218462242200dc38f0f45004e3fb890d00260e9411a801b004202e485283a902c90b9e189907e83670e24132901a811f09d466240138fee004c0b2402586ba3082009c3a70aae1fdc0d982e706ce023c2d18595004a004c3ca85290cce106c0a980f507520abc63743a78fee24341188504874b045c4c342e78b460b9c2ca83a50cd61fdc486808f08ba261c04787f7046a116430a886485cf0b9c1d2ceb9074a110a173c3a50aa21fdc48685a30b2a0e9c332842502920b9c27a84fb130d13d604787f708bd110e6f783690fee24341d48269088513b630a8780883f0da4666423987161e7a047c7f7121a023c11c8231083d08e63fb890d046208e220ec2750d8d08e604780130042027c1d3841d0b4616543328239074e023c20e85a30b2a19943fb83a904d20e9c047841d0b461654332855506ce1fdc4868443075108e61b487f70471110e66284f4883f0e9c20f84ed08410e963fb82311219023e3fb890d11da110c047859d074a3eaa2cec7f7121a168c2ca82310ccd023e47682350c62023c36085a71209023e31882350cea1b1431888ed0b3a165404746758c6223b42ce859504ea023e33a861d0b121dc404749059292269431c89ac8a0b1fdc282490183f207cc7bd48ed8b46165447686670fee08d428291e50a32428a476c2750c3208d4363408d8cd60232432c2750d851fde85382358fee24344d487f7121a08d41d3886508aa151c6e7841f0cb231aa432c23502c609d43fb890d0b5e37045f5481390aa42820a0c4dd02811fde11882348b4f345c49a450786ce333a11ac2350a0e24b44864507846a10d42838013074e151c6e789b1083e18c45b980048a0f08d448889c3120108d628388ed1266004c01082351352169c04f87f68b4f15244b4833f0f2908d611a89508a0f24cc47685a30b2a19942768507022e26042b4890c8a0f08d428389a912122432283c8ed0b46165433389330b4e141c48645a7846a2422276c5a30b2a24643334235846a23b449985a30b2a204c276858b0b4e199a409cc6b0a0a1fde2b4857b0b46165433283a7201a109406c86759026275c4af8639136d169e49985078afe24c2282c90d022e24e2276c165046b0e2c2d1859d13520d9c4868117046a15543438269198213d211ac9a9121a045c49982350a0e26a4486811702721544806856b0a0908d61b381390716169c1a684ed0042168c47681ef046a26a4486811706ce24cc26585010ad637bc08b838b07820e8c18f893d0ce913b64d4890d0042168c476813907160d9c2d3834d03de1fdc11a89330026028c2ca866709961544276815301aa33041d191a505f621942b988910fd2241409645a78b4e168c2ce82690d0d169e1b3838b0b4d24e649e894113ad23b6476893906e20e2c2d1859d0d0e099409c81e5069a169e01285a719fe0e8a49ec7ad0f52274a49cc8ed13522542476c5a30b3a1a1c0098021127a028449c8973131623b4486498b93162fac499498b927a168c2ce898b0d0d25ce2d1859d0d0e24f44b989691317098c6e049738b461674343893d0042004c050893912a125a62a489b0927307941c885a30b2a00942d3836504ca3704108834d0cc633fc49c4951921a045c484493d92220b0c2d1859d0d0e24cc0b18265127a243408b89418f5a1ecc4ed493d874e151c4d880050afe25420a2c35d03ee0512259c35d096524e61b483a2926f18e4338408f8b5e243408b808e926716bc486811712d1188613286209263168c2ca83a718d6107c21089198aa61992484c90913361ecc4cf49098f721edc4e9408f8b5e243404789ad0f6626ba478c1251cc523b647688f0920b36f44c58105126123c64cd87b113ad23b63d6899091d30d8c4b941178462045c4884239999e0ea208bd169022e157c118856d004a006c478838b23fa043c48484d302ca1eb41b38919066608e458d890511da114c474492d8462) (q (ReplayFast.packedGroup 6 0x29e01a816309c61cc41918913006a23bc4ae803511de138c398831511d60dec19189130cca0aa415788df06a20bec008801f0e12155c481815309c2028c053839710923fc44758019004605ac46e810d02061b44763890709e224fc4904731806a199427185970b521cc44a3870f064e0e3c5c6497784a6121a4a9c56709d61602332c95312261994398495d8f56245a332c6650f5614a448b495982062556270910692a7138c19180e1006a23bc0b6890b0a521ec448b494781c205aa053cacd014d249649289d90f6a2752492c7ab0f5e2742490c59f0b2e05d4008801902e601e430e81d891f70db486748e5939a272c3d589ce8e6300d40b14335866a24844bb44e3806a138c4774665806a23ba271c73109c60c3c48944e3a086337401a8011003201e430c83e7014e3d9207cc5571fa1029e47788df04b2243a01ac38b002205dc00c8179003e138c1b48b8d069a001401a863101f2029a271c4e302ee00640bc839d0cc9138e4bf84e311f625544ae836311ca256407087ad12a523964ae83630b2e16a439f8b370e1e239247dccdd06c625742cb85a90c2e1c3c4ac8b7311cb0d8c4a383670f52254c47d8b35061a3a2a271c4e312fd19961a6813919a200d2271c36706c619940ba817902e633444d380e119ba185c30d89bf13121d943b88d0b131e245c1b383630b4a167c2cb8011004616a431b897911ca24944d580ef01b60bfc2718e86931f264c31b898e937f1e2448b49a78b2e16a40b9870f131226fc4eb81f5134e36ea4ebc63102e6269c62d49bf82e607e40fb8f13134f1e243aa89d8931326240fc81f71e3d26266e281f51bb125fe0bb817913120d324bec97d13b225fc37289be92fb269c4bb86e112f919960028665203126f61e58f22934f1b8c37389bc8ccb269c1b383630b2e16a41ce866515121c3a332c8d91512245c66e88e70cca2d2448546658b4a165c008801902e623ec03c861901b619944eb4b498f52244a544c91719ba185c070890b0f5a243a4ebce891d560a5473949a7873a410a4c4c0110032007c09c809f006925c60bb817906ca41d4837834c92470c94544406586ca00440bb8173003e09cc03290749243036c491491f8cc641d247dc0110046058407748f5827e058a070c17702f2038447a83a1073e0e6c490834c91eb038444dc3250e6305d4008801902e6313466e421988ae226a070c21909e6159c07085970032008c2d490850e621c542c0893d0e5204343bc906b09891cc610c8567210a13cc0b187310b02119c09c85670b4a167c00c801f20b611446d0473189e6159c00c80231fd21cc40a5421991ce23bc07089170ad224f4184835b0f0a241c46e88eb026e0dfc1eb810504f61ebc3fc87fb1fe21ef44878839109247e416783970432238a42ec54509f2160219ac0dd01be247a070c0e10afe13f4008801900f20cd42cf84f3078613e401180f511ea25c442e80dd11f6247a47ac57f09fa004400c80790b3e13cc1e180df10ba23d247dc4fd0022006403c85490b3e05d40b983750a52054c49f87751f6d217669983cd1d190cd607084f912050386070920d234a14a41ba813911ce1524008802301ea05840a9890311de237436e8549115a0c2406f834f011218c42d2801f086a15dc20d84050a5a118c09b88fb11fe14e41fe85650822220442e83351e5924fe008801f21aa2b3405140e191ce004401180ef11ba2d2446c890306b205dc0bc80e1131231b40b18369127d26264ed85491842137c26887eb1fe2058c1b4858b120e159c2c0898913ae269a4c4c1630b4a165c0bb817308a2115c333820b13120e6c490901893af159436590b511c623ac18d89d697d711442c04b8f88ae16025a4c6fb0925276e008801f013e0b0c63e4989802205dc0b9801f02c602841d0820a92df14a433b8162925f15ac669492b82ee05e449f492182ea004400c802302722e3c07789db021a2484497892b020631fc63d8c5f058e04940948c931812321c17b8c80925f008c00c89db021a05d40b9892f195a326463f8c67059a0a5c6708cdf0ece2d22497c17502e624bc1498c79058a3252497cc63058a317a490c0230032276c086801102722e3c077892f124225bc06d8c6718be048c0828c6d216226224edc34502ea0064011817913b52e3e008802302f205cc15b82b50e0603c24ebc1750032008c0bc838d13ae442a5c6c13906ea40625b9c959166f251c371895c966b251c06d891a966315a48fc49db85de275e78782f093a727344d087a9133927363d887b713b1258613d8cfa8c5f1c9c390886512c1147617e8f26867b190c28e87a30a32148c3ca833d0c5d147619c83430f2a147431749c98fa6423a4e3c7371321092e17e8f06846b0e340f2824b02720dc41a68283050a08d40488097004d271621d8fe493871a043d249c1a22e287c5148635145926ee4dd8d451da2049473049bb937634d408f8e849377046c08c8d7290e721cc41d49b9940e10e450249b7957e10e455349b1802a002c05049af82160c0438d83831ff526b62678c2690871e1429d884283db07b479b49a98d96094c42a49a58b8640da4d1c9410f41267e39b87330b39266e5fb800f219508d60f28245202e08d410549958ad243f24c8c56b0f39262e2ab91a50a52252480049879896056a4c0c36f0f2525ce2b485490f42) (ReplayFast.packedGroup 6 0x1c4c193854f0fa50b560228ce701e1063e13183b88183181c0c187f3031e0b540f486f100b101fe120807f018108a61aa878506fe0c0c11486e88fef0e2c1b485530fed127624e8ece90cb219406d80df15bd219656780dd17111bae14b86ea904b1b343a18e248dd71bac0bf462f8b8e189402c4011802218ba3fbc01113451f5e00889be8fa700444e5471180222732009c01100251bbe00889c88d33004449a46938022267a33ac0111281191e00889488beb00444c545ef802225ca11ac011046916a600889188b4f004438845a580222432074c01101d1168e0088dac8b3f004437740b5802202d22cec0110fad165e0088908898f00443e944bb802223b2230c01115d5065e0088196866b004423042bd8022191a12dc0110d25084e0088698831b004425d41798022222a0bbc01110c905d600887f682e7004433a40f3802217d2070c011098d02de00885a6814f00442d14065802203ca02cc0110b39009e0088026806b01648be4023a30e1e4a00fc11d02523b0200cc11d024e34fa008c8e302d60634053817702e600444c48373041620940b089da80230634053801100320584032401991de007c07080190021007e0c680a7002205cc0bb87f30cb2007c18f8175130a084a00fc177031a029c807801f1166241a008c18d014e05d40b98023016e004401a81d4802306340538023002202de0c685a50b2e0dc404e891e802306340088035a39623bc1cc8970804706340538177006a403c475401182f206342cf859702ea05cc0eb861d07de004401a88de802305e42cf8597031a05d40b981d70c3a0f1c05385a502ee02dc0088c7d0cc636da008c5970b521c3c0c680a703e200440118407013a413c19a40b782f2167c2cb818d02ea05cc0eb861d078e0af405381f10b4a05dc2d487f3120e198c0a48407239623bc5e780b711ba096c7114179831a029c2d2859702ee008c0bc817301c2240c47285ee857b063405385a50b2e05d40bb802302f205cc15e889b1242038448185ef130a23963f98907201e1c0c4a28662904b2094477489b82d60af40c6889a857b0af4471c18d014e0d9483a8631000a24aa15ec18d014e0af44c4837320ea18c40029019072226ac47742bd91ca237c109c8ef003315a40c680a702ee05cc8e5813906e2152c1099075041600642c0814912ba239c2b4818d0b3e165c0ba81770b5205e40b981d503b20c9c35682bd0f3a1c342758928803306340ba801102ee00640b9801f08ae115403c80a303b21ae410648dd91fe237405788e291d7038446f43358b2e16a43878011004603bc0b9833512fa096c73a4035831a05dc0b991b500691bee1a7899285df022c4b185ba84d7159c279844c831b063413582ef122e23ac37d87ad031a09a44cc48eb8f621bee0c6890b04d206341c882ef002205dc00c801f11be038446791cb11dd063637d818d05de23bc48b87af121d239e1c7901891bf24944cc89a10f4e26720c6c2710319084e04e865904251bee1cf892b0a4a428c2d2859f04ea1a1a1d0c5450df50636177891711be238c3c2835f074223bc3d887ab1216244c49e88dd11fe23ac09b80af031a1b2a1d0c8e311be078c128839b073e24ac29288dd0f4619bc11788fe842705dc0b9837104250bbe1d0891305de0e6c47783790672094418787b50f6e243c4858271127e15241c788df0f2a23740b188eb06a21af40a98103072e22b406a884d0996312246cc46709d6130a1d0c2ef073624840b542ef85de0e84477891b104b263c48742ef9236243c177839f131e23ba177cb8d0022008c0bc817305de30244bc42ef91ce0bbc80c8b8d0022008c41280ef18cd20965c680db11b10bbe48d890f05de23bc134826f11c6237446f8a8911fd0bbe17d8b8d02ea00440bc81730726274c4bc882506de0adc38480a912260bbc18288ea92372e34128826b04ea09c4477891b132e0bec128826b04ea2e3413888ef1236265c008802302f205cc4e9897906de302615b870901e1274e477830911cd265e47788e306fa0e5c4248ff111fe1b2c46e48e593a623944cb4c07830e308a5fbc6c70c461b225d7c1dd0086075a12ec88303ea09725c7c6111949145e29f83fd0a2d2dce04184150e992d261339016966f0dd483d49338b8617043c746fb89ee2e3a317c62f0df624ca59ace87023235d2480c9011ba124b6266892c85530e0c1544add8796371a544c255187907ee12a81fa904b0dbc41249538a8a254a0a5c4eb029527661b28c1093870e444e142e7870e0b9a27ac54509e91416022850485bb170c16e49058686241245ec4171179275e1f091e884530e04114422b865e08aa0a7c139029d0626195818893ab04ec5d7434982f233aa13fc34904fd22261a78888851f0c1c14741fb86be07ea0c7c5c1031d27461c38cc0939f0e0c56e49cd8ad6267c3d049cb8ad626fe1b4838b1347268c85149ad83ca38b24c4c373131126ae4718257121d269e1c8834c92370d441a9891a904b05e40b9882492e325c401a499386fe343c368424b8dba092a4c7c7b90f6a242c49089129313195c83a497f84ea05b24bcc17902e646fa4aec5a50022006401185a9003e01e427884f7080636824a3c6af0d7a0922490d10301c1241e0bc817306d60ad2481c32301c11cc623288748ccb157c85a44e384a60e5a154c10b1359)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x92e1c08960845f0c7c6144229913224a20fec103176505a635e91a4828b155c8684011802205a455d822f15722cc451e814504a20a3453c87ab06fa092c55e8a2506a207f411489f083fb0a3453c824b144a0d440b48abb0f562af4008822f15722cc451e837d028a09442b481fd06720dbc40787a114a630dc33e86790616258c1cb8ce315590a36008822f15722cc451e814504a2429c139866f154628948718a0a845f05a455d80110f4e1ed455e80a714f105160088145144a092c53c8161045e27c2125c169157600443d587b5157a435455c422f828a2894008838b014e0d9455e83a30a86282c55186cb0ff21fb42fd831f14a505160b48abb002205144f8816114f21eac1be835104a62af4114c375141623945338305051905160b48abb00220d740a28a790f561ed41be8253157a2ae40fe836f101e294c33e86790616121c1cb8a97109619543f6896312f107f6008816915761eac55e85490f6a2ae45668795152e18c4177414582d22aec00890a7014e19bc55e8aa3220a294c3718a0b0a86078c365822f0ff21fb446581451c1905a60b48a7903fa08a435484da8453004412581fd0cc205a413b889b157a28f451281e314f2094449e8a67141608a40578aa2913746940bc86b10a9b1c9c1d441fd941600443308a3d03fa28940b48a790d522af45518785127a299c2a68a5305fa09ec1a7837b026e1b2c7f88849072e040c3cfc7f90ff61ef441c8e648d53198451e80110496152c7f082c314162ae454b8aa30ce315943384661849605a453c80110ad225cc1c888ff157907f60b48a79002224f4533854d14a60bf413d834f04960dec12983971096207441781fd157a1e147178137141507f61a78529234a1b74318829b129207f22a6c24b02d229e4008893d0ad22c6c55e89730f5e28f455c854d04a628944c2861706461aa444d882707511536008893d14ce05a453c8a0b0206044418183231d81136e55e87af04e22ae2148c3730bdd0a364c5839684ab185c44d87808497058c0b4c01102d2092c51e82690022429c2b490af049628f42ce80a7157a0e2c49e8a6711d2294c13d82ff195e2ab419284f9171d092e68c8a2503c6092c55c82550022429c3378a0b045e2a8a125c011127a299c1c080a7157a150c146416982c227c2008cab705222af42a689f102d2136c53c87b70f722aec55c801112a20a1488e8aad14a6092c53344db85222af40b482c3152e2adc2a6886f13e20e2c3cf8abb0f662ae4868911d154614642a7855d08721e843d18aad0bca19e426d81730cc2294a3cfcd1902d119c633980af0d96414c4e241698a9a28940b48ab70a9a21bc4f88291157a1e7c55d87b3157241e454b8aa30b7619c421c855d0fda18c444791e50ae6153c7b0479f85222af41b4879f199e28f23cfc79f157225f4505479f85222af43c5c36911ed15361488abd156e14a48d283750aae282c2e3855f0f16289457b82c30c962ae454b87b90f6614cc2238a7915760e2c1998647032e1e7c5568aa30d0a13742a68a3c8f170a4455e91a50a52171c5058ab70f1629e41bf87b70f720d4455d8ab916360a143218a5314ce065c17e8225154626a451e478b956e0a4455e8a0b0abe469429485c715461e2c55d87b3157241e43218a97132e1b2c51e86810dde263a4cbc4390a663fc444684850ae51e2e1488abd15462adc505855f234a14a42e3837506662c6c376894d155a294c55c8a8909ba037c51e90f90b3a1c5c5334291956e1ec453c87a915761eb455c894d02c90a365058361026a2a8c1c58785042e1b2c05781e3017a1fe43de87ed119609d46ea8325181a0d8c529828d052238f40a2878a932738cc85a498b931621224c7d0b514cd262e7f886cb154526260f283910d02099c112901b18b21b5c2f682bd169125f65448aa292f3328c556497784e6336a4b9c7af23f22ae24b8c6750d3212fa3c7c56b08ce153c3c787950e0a0ce419f871124421e8a4b2c3690b49258e2a780b70f1d257e3818dca8663167c3bd860b06620162142c72b188e148414291130e2e19f433c8177198e0162142c2851e1525464b282f906de1bf428d85190c9e190c4a8819706821b6c3ce867d02ed1cb6396872300b111a62a787930f1e0cec32d8649098e1bbc234859c88c31e8c4b6833908c214b43128794860309ec1808c8c92bb19e419e49498112035407c494583d2079c6d045f58aaa46942f383750aaa02d40bc86230be92506349871113220e442f38686927f024c04c8026926b170c2e08b3692570e1c1b38dd4924b2f640964921a34a14a432180b7123f19f44e342d18cfa15520c4c18905a1246e2a787d692331a04677491784ca256a014c0290c3923662b388d8921b44647d2890c922717ac429490f861e0df44bb490d8cfa0ea2485c529234a122423f88bd01f124262a581390ace14a48d285c70c861a4c1d4867d02ee05cc86088bd080a373407c4907872217ba444c1071111240e1c988f4920315242c048758dca21d2436c87710d923fe1ba85ee91df152c84348ed8a8e2faa475c71b0706042c1ee48e786ea23961c785ee91c70d8c87248df859a257a46eca7b15861eac560489b84e2060c5e5488b8bf62fe44b047bf8a921dd43b787930672396a378c2ff06062e0a374d06112010ee63b985c30bbe1b3c17182dd0f7e) (ReplayFast.packedGroup 6 0x157c5c98b970f6608d45db4b97972e264c5dc4b938abe1eb43d48bb513262e4a57dcafb0f522bf2406c55f101918b62ab87d28b131b742c444bf8c5a10120d5c1ab097d2256186889487d30fa44f0462d8c5a0d3255ec7b91579008e01180f881830c8c06045178f0a145a19ec359173502ce19e80b2854b166415248e3870e238a3edcb990fb52eee0708010831f07940c749a58eca26925d1c2fd221926f62d989bc96f3134c86c45a386ea168a47cc7b70f722fb23c8c95d06de2d6c0b9851b0f22193c0bb869311f113be277855496bb036c8644b5b86de05cc3c949f193e22ef421c8bc293e311042238bba89df0b4433c84ee83cf079c0f4840491331edc3dc8b78828314cc0a047018e022d72414c7ad177920860f487108283022c0a047018f662d6a310c36f0e0e1e421c4cbbd0f662efa0bec21f02f90646605870100b103a607480f8808f0644024804701f100fe01f89f0853f03d404080f88367075c78181dc81c320845c4825f1042038467282c3139103864108b890782097c41080e10ada20a40d940e184be20842b6882919ca09941b2838903ca429431085e901c20a7c44c89971391038631090a504ca0d941c483a303ca2e8c0d78a3d0ad61e844d3814f01c101560028c3700a92f3662d80af0f522aaa410c25f10422f34233856d04e615ac8518c4b02ca194c0c3814f041d319e53687a914dd318e52187a91489317e3718a2e98bb178425f4c5b948602bc5544bcd84be40ec410856b2146312c329856d179a18340c38165028a2b3e33685cc934728443d48a128b5f2aa45508a6313da0c04527439b8b5e1dea100c2c30736469410089a2935b3ca44d648218ada05942b6825f179a0d941378cc502720d942b5838b0f421e8c39b882108de2b3a627d06d1d723882626c091029247b249ac9350c392b3e0a78ace91bf176c46f41b3871207941b2909d069a276418f836504ca33141c48f290499038618f826503ca0d9436b8f2919d228f410881af01c206ca625c679172920863d088210f4531263068058853f0d9414f83a2972b0e2c3884295870e420a11ac9931729026e14a90e8810f079404d81e50cbe06842ce8ced010d06a61328621035208d261bc6311e7130ce2e08ca6986314648a24acfa3362b3a320c56b0c81110e0c18443201d30a62338c31185201e2618c041091d2b3e5678686985301740308fe8835706ac2604c278a3614645518dfb09812cde0ee8b3703a930760c381d898273abc02c472d8f021cb43c14b6f8f5a2dba608d023097d30268108d5f025604a469745238a32148c2124bf98b1e370a3bfd1291e521dfa5f5c13b20c92f664d891ac97ab0c947a04bd39d023da408d8ec68e5b172c3964bcf9d2e361c08c8ee49767146c5518fd3097d084610885c904152e8e678834c92f318344bc44e589ca15ca5afcb5f0f522d7245ac65911692e6e13d80db1bc10956191825489df167c277419987fa02bc0cc4b9997321edc3dc87b117f92e665cc87b30f5a2f525cccbd10f522f4a5c6cb9d17360eac5cc4b898ad647e25c1c7010c161e0a5bfd12101512df63498990925f1c2c62a44ef89de1ca43bc8615125d2d262f084c4925f13bc233856b0e5224bc4c89007097d2cde2e2861c952f437454b8ab2812b04ec6274087810e02540134841908227bc06d8a5096232c44220843915352c46553844715252bae2af855d140d2b7e51986cb14e92b3e0f48210934f07944d34ab9861e322a410c73315720a2441086929573163c2c985910512431255bc5db0b7e237a378cab90de22adc5d14acd82121e8a55cc6f115712af63d88bee8fe7060c13887f29577157c5884ab9861e0c245bf4ab7861a2df2556ca9508722a82551c51b1e112a5e56486e714b129e65008a1114cf1eac5094a5389ba139455946f1860e1bc2043c087004d28f60f28263041528963bc82af0f011816302860f00b1282e23684c28b5f163c38a40878b5e021a04bc1e504c6025a4f8c04101f1276e23686da93a700742378da0830b003407a80f8812f0dc40c240918122025a4e6c0611c61272e4f987b313e927264e48ac90f662b1a4e4c7ad0f522b124e2ca110f66283a4dfc9bf16521ecc59349bf8f5a1ea459249ad8b5e0d324d5c4c704491e3600b800b01e90a960cb867d0471032638c89928047155c1c4813906d207944ec8d0d0046032415240b38aae02ca152c13919fe3432100c55702720da48f285290b8e192c100878d00460a94389441f84de107a4d4cdf108f636c24d1c20501f10cf6340833d23f2146411287270e420b940bb8cc693433cd40cb42e5832e431a04bc097004d02ce4cf839106ea04e458d82e50a52469437686f9114e1674455871701660a2484080f885cb0dd42948cc9016a1bb4172499f9e6a191c6a982e58b3a1c9c863424f85ca093a4cec7210b39266606f812c932f19743258058931f19cc4e2498b971e065a172c2e50dae31724c2c593193925f64d890ec92f309c4681418986fe0c0c08181570ffa1fec7f88823107221240c4485586062152243c457090d25de8f0810e88e709a418c8cc5067611ca4b9c5650d51252627e8c3292870d944bb49298a761b9c706484b84e630a235ec45712851aa61c181030cc3037486444db8a8e1144243c4fd210d0c161f882ef8bd61f72146c2671359)) (q (ReplayFast.packedGroup 6 0x6168d2864f15ee155c4ae837502720e3c27f8999030908c6047825e828b182c02c408f8e9e01940a0856d0022134c3d4895d028a155c152808f022214cc425823116b619f421c484b940a298454e8f111499023e272808e8f5301943a78367071637543d44829957a20a23e6c105051d1ea654e87a9153d1bae5d487ad1755189e17f828e8bf72dbc5b5428f851e17ea1eec3dd0bf5188628587cc8b7b16f43754533820e041457944ff92ba2d6c20fc58f083d08ce189872b19b61c5c119862b1311138e0a08010811f155c1ba8999011d117639a84c702ee1882223c44715a2037c570444781b603745c5441f8cfa1bba1eec0db061a32ea165c309069e0e5a14fcff3049f0d441be84e28157118c1ee406580ca1d3c223825f028200442698b110ada11748d285290b8e02ac50782cb0cce188c11c824f053e0afc3b3893713fd0b2e1c5841f049f1ecc50840ab8282004426985330aae1f5c2ac8b110ae6223443b8ff1234a14a42e3810505620e141c18159049e1ecc05586670c4608e40d4c719094902ae00884d30aae1f5c2ac8573111a3fc40ac80ab0716469429485c706ea06a420f84fe835304e40d489a7214a0b2c1a444ff98b60562127c0ab0716469429485c706ea04e45358a41016606a433386270c4646241278238888f01943a7825f088e13fc3d68a1289ff283c223c533028213fc22387ad0022134c08282b1070a212c1b38ccf1489212e3d687b3159113fe2b689b70282004408284d306ce14cc15883851392333c520429f86d2311c59987170a321be48c791e4851f036c65d40b994b61ea452c408d86ca212a032c56d02d60e2c0a0856d0e9e0d9c0468af712ba155c29482a5051e1a04112826d00ca177c2f585ed0d8e091c124845903d6206487d80b901f2016c84683f6851f1d3c2ab895d15ee15b40a0801109a60a7c147823109ca2d6c08889ff0cfa041c21cc2390bd63b6a147c29f0e9e0a940a080110a66023c4ff84d30ab628444fe89fb137209ec1c0857310e60a3a14fc74f054a2bdc0a080110a66041414f90bb09ca2b6c21c8aad15520aa4531429f820a0a94299808f15b610e452781ef95523c44531408fa34a193c4ae8af706ce04e41c586ef0cfa27544b28177052a07bc006829e811b1d3c1b3813902820044269855b071623144a891f90d02089449185190e3202346ea836719360bec136853309fe15cc4468891106a1fa409680d502a631c4876808f0492229457d408d8e9e0d9c64d813912460504008838b1baa09b4112868109a6156c299814109fe15cc4468ff102b202ac4668249112631840de808c92a31d3c1b3895111ee268a4a8c8c50e9e0d9c0a08011071637544a84adb89a6156c2b982b1111a0e147f8905492a3134c29984ff05620e1463148c58e9e0d9c0a08011071637540478107020a2bea27fc439172d0616377867d13aa16940bb90831b4a06140f7423192a208c2198c107020a2bc218bc72b0e2e231418b86790cfa0cc427f920095af0d9c04742f98dfa0be418b864f0c86084c61f40e98806007400b908101d12586083871b12c12aee3738e3494a71c0c65b49f184ae2b1a4d5c10715f926664ae89ab0c9e1e524c4c1090d0e17a41734937820e3b92125c10704950ebe18983ae828b05140b249239312269a383c107020a27fa272c5290e0e469409c83630fc2256c31384e50d621bba152d1a50aae332c2e382a502f11f6e08387da91f329241868a7e911f1b9471a42298bca08a21c4c0df16f108d635891a48283223c11a814123fe0e222aec55d15750e262b591f911f20e22414c8291781223e81d888f046a2a6c3d98a9c92372c543d98b168a9f153c913878e911f2e240a048458dba248a3edc2ff133116262318844885311b47854235828215b411a856b072247fc5c48c050f4226fc34186850b46059211ac0e1028215b42b5839123fe2e2460287a10d061a1411a87db0b4610a211ac141171215b42b583910f421c648ff83c10b1208d442fc363063e31ba406c56d04d21ee23e9c16504da27423dcd08919b5162631681648adf277404589f889cb155c8d288a716b510a62728429164a1edc57f44e58f721ecc5e28b3b126e2b6a214c55f078210a43f58ff1216a2e843db8bb488530f04214855f0a6613943db8ae30b762d42272d04713e21392214c55f08521ecc2c444298abe22342b78ff115b610a456b4589911a3fc485a8a6a8adf22344478ff10fda42d42dd8b3888fb040c1c18b5c8283050423e825e8283097c81d814118c514be1b4808e8283097c0a0850d0a5e142429985350ade15ac85187d30cde2c64259c96917d1050612f81410ad60e2c3d0873721460f0481d8a9d14c21ecc3d48a9b153e19e43c8891b0b46293454a830113d511f63e985570e9d050612f856b214619bc1c587a10e6e0f0481d8b990fa6246c2ab8a53173620344e58b11011612cc2dd8ab10fe21fbc0a080dd10be21c4288850f0822162423e480da07615ac48d8a530fa6155c07087910b5e157421c880d0ae6223c3f6905e97370f040708a2b1432288c4ef87b3060228a43c88a1697332e5c40689a2972f2aac3d48aa8972727dc3d489f491a7040c18389868b1318c42c4483f907e2fc43d98bee907f1eb43d48bec83ff0d7c31d87850b76022c3f587f111a620fc40f81fe846b) (ReplayFast.packedGroup 6 0x3242b687b3154e29044968105061a1b2c1c28a9b1fda1fec32480d50fd221ec37780f9025e0ac47a6891d0d32201403883f515191bee3d98f1114d50f562348a9c85af2b145158a891551089606489c882bb09bc4e840c984be023c06440e194623c4452140c984be15b406487d301c2268c12f80c915d6318c387838502ba1fe43f690ad15ae2e4a070c0c904be15b43dc839f11ed032612f86fb18ce268c064822517121c640088f2705ae0bec0c983d48193097c57586fb18c6319c1c089a30e1e05743fc80bd0716038439680110ad603243d0472d870204dc13d84991e22042c0888a2b188a38ba387cbcd18c503861c080bd04f62eec0708273011a3c44085811105f62b2462d8c4506b6055c70746fb8ada1bec0b242d784f60e0c16b46fb929a097a374c29f14850e6e88c8fa50b360e6a362c34f163919ee30687f68a6f47f41a0828906721ca42aa896515461be43c944d38cf61cb2179c8c9125105561b0810508ca037461090c90fd63fc443b815502b1069e29b84d30a1502d617982f50676069c05a462792a2414c0af414582ea1b14364867902891816368810b026e0d3c37d82fd04f61812285c1070c4d10f633e86c68563156c21e850b0561145628a842a8d3f30143418710832b244415a402f805e0652119c36304651a562b289688d1f44b43d44317927a0c5a29ec53d18351a2e86a88a48a3f14ec55d4429867e147a144c723085103460688288848325c43ca40878482021a302c3810f3d146628c8bb28b7b04ec4e9446188c21e7201cc0390b7907de3748000836306c46e981f71b5d06c67a481b11efd15ce750847b1fbd154e2e3870e86fb0df4576433784f60cdc36845358a5622ba286c557234a190c5ad449f855229720aac155093d140663880f8854b0ffc3024141851605042b6885f02d50656029884f03290a8e845898d1bad08c638582a31155086e345821b0d1e1a547ea421b9fba1a7c7eb4201a24a0672076c46701d906a6448815e8283097c100857302820efc118838b11d2086c15283210ada0594280870301d60aec0e281a90ef5140668c81050642134c2ad81a9047243f4337895d0a0210d46184501870a0ac428689690a6906a61c283d70ff621ec08284d30ab606a2272c8f11a8d08c610d8a130f5a283a100c25f0462140404790bb12b6154c3a7820109c908c612f82310a030efc4e4423182821264088825f046215b485d8501011e050408284d30ae602f470b80af111a1ecc554423184620efc4df4231905608c4032c065123520ae83c89c48aa70e2c1b185530a3e4794415891f047124b620380648283050400847f78ca21b220a0c25f077e05042b587f720762722380c6170f050efe1b1870083570efc0d54899815e2aaa0c8cc0b0e520b442aa8679032201643058778911b02bc55345358a6a14c45f947b795122a8231fca1b151229d2220ca0f0882281a2b9c63f145d137608284dd0a62157c2208573111a21dc496408fa0f2023a31fc25f0c7e25ac3db87ad14811ede10d8a448f6304a409190c8862f0f0418b463f8c7e1ec4047907918c508be128822e8f6329043d98a428e030c7c616463f8c7e2264380463f846218fc5af87b70f610a2636c828892c7075c5d78f4291c70c7c15c483783164142415c9890c56238a3d8c7b116f51bf638180eb1055086e37e85290e9d055e09b81030f3e055c10e821b106d25767ad901c90270dfc40943d58d020f524aac7390e6a05d4210415f870a057a49dd19b0b1e4072417c82f07920f3c2ae482f9b22361a410c06b021d1c967a6894b0e2919ae2e392050cd5006680980191cba0484697467586862082292c5e500b1147e28f85250cea25b220fc00b01dd02de4ae841f016d188606d812d0c420a3a1aec35d23c51c16233893a8c4318843f242d782160b5c36845a5a16a264c87c87f90e861692379c7471e41196e081830712a91696417833c8a17142c24f44698b4a11a4324865b0de6167437745a58e4a11a44b187050d0a1bba172c6830d0a16920f6c39119920b9405a833b131e16740f68058931f1bb484c42e58b321a14172491f8c92196c263490989a2441a435c8490a2640b233ac6750f41011e1ba85572376011a3c8c3fd121102de4ae8963016e193c4358176853f0a7c36544ff923e1e4222ec95d09fe444c39c845c92cb131455186990f292546057898e92730e444cf851923221e8434189a08a9f119c2a7493786c21b9c65187cb187524861b9878f0c961692435c4c710d521d623284cf10e924262b091fa919b177449a44ab8f461e847a685e502121cf42559220918b0dbc2f748a58b1619dc37681770c02190c3279103064a09d465c85ab0bda24c42bf8bd483ff078c0ff44918a8a124225dc38f022a1e8c25d87350e7219e462486c89123200428b4873898e0452425c6311ced20fe40c915c90531bd40bb44e389c644622a6c67d0a991ea649089088dd7312c8d346658a8218e404585bb1c56436a2fdc3730cba170c3cb455d9f8a0f446c444e39272179c89d8248896704e41b889a688731ca41d442a58462019421c86eb09c6134c414883f054a19947f8888d0abe2c4462785728873019411888290e9e20fc152836702821c5c2ae866f00222c4426981050872333c2fd4439870a0ac4286853509650a9658a87ad1631))) (q (q (ReplayFast.packedGroup 6 0x664553412d900a0fec5628a570f5a1fdc4f9854b02c20db453e830f101a1eac5638907234a1c2437a88e514822ac453584e105521f9400887fb1fe21fa4424812d025e093c06a80711452054c1028209132e44544e3480d8f5a040c53588e5105d1fde40287ad0ad20fec5628a57101a29ac183890314fa029c85189950fee2b1c3678a4106c216744ac870b156120364068a56905f1eac563480594ae20bc4028a7c905f1eb452b882d158e0fec3d58ac4905b15244c043fb94ae1eb449e8a6b07f61eb44028a7d060613cc8ff872914820c8c3eb877d0c361c0c5468ab109be2a9c05e80af1c850fee3d6880502c642141b6880d14d60fec075870309f2124a1fdc7ad22062b1c55880110ac604dc4028a7d21421fe4232884307f60dfc4b3871909a20d54181881321ee03542b484dd04fe1d2c191915a905705844f9480d8f5a24f41c78ac5118a2b1c40287ab14f9201642f8a410fef283c3d68569214619bc1c58363063e0e8c128826f1452438c55347e5a16a159455347d786461e023e9c7af0f6a2f9a396c4d10e591ef6081810f10d62e8a396c30901be43da17ec2fd169d1486068834c821309a412f82690212029c5224109821209bc1348a14821314843d3826f04ea09a40b0872d0a8a18dc3c390a70716396c2b4893b021203649108467002215a451c89fb13c2290c2b2832509f2311c51882bf0706042c76a8ef102524322396c2690a421e9c0b08569147628e44fd89e11486159462386a914611b9e2c78c528a4309a413a8a4089cb3b9c7cb811b1d31126e7528ef502363e7a24ac57f08a7114c272812b025234b2229cd411da6049c72f42ff820a041c57c42d788aa1b2214dc04703b1088e3a787b30e5a088c19b829b0e1e3ae43ab85570fae18b42ac801109a2114a14dc74f1e220b5a111c72d0f661d3c1c587170aca0a6c4a6822285371c3c4c98f110e320936126801084471eb43a787b30e5a088c3ab878704f60e0c38b85650dce232414d80d5216a264c3fc871921fa148424a82ff0f7a18dc458872a892b1eb43d3870f0f0a1d3c09b872d06ce14fc3d488b10e5638bc667825e85ff154406a8e0d0dba125214dc7ad0f4e1c3c81d80110dce20b43f2874f0aca088c3ab82ff02060d6c13d813705361b7409690b51326132c24d88010e32145c87e87a90a423152373c74f0aca40b2111c2ff06b61e1413d853b01be1b9c14d882d106620d442389cf24121c6400882230f5a1e9c81d870e8447040c7f890b5044615644e1825e8f7b1eb419b86350f511eee1e080108f6f15940ad46618ac6041433040238046249a3d9c02314d11eb60118abe8f53008c54c444f8046113a3cfc0230f7513a601184e88eaf008c557474f80462832396c02314a91cae0118a268e2f008c552470f80462b0237dc02316ed1b160118a8a8cbb0c743c046538e321372324c4f70925063e131818f123233bc313837106ca058a323c9e90c8e27aa0d2c6531a11063e324838d06e2079409c908304c633bc0c7859d21da061c60385c1034919264be818e8c8f10dc4f6462783ca340480b45e3861a18822b6c4c1117e130a2afc5650c4d157639b8b468ab7138446945318b82476a266c4cd09b9141e2a4864689bb0e4472d44cd933a47d2242c3391c51110603083c287ab20bc1e983cd0ab90ac601182b104550e6e5b8871085630ac4561438993e229121bec02311b90d5e1318cbe869344642f0839a85cb155c09c8529234a484c45e82e4866f008c56142fd969618dc31a8b448563008c15842e5a18205da158c7af157d097e0118a3e8457008c53d422580462abc53b80a7156907be13483191979078e12c8a2283530cc400841a786fe0df20a0d18b195102e64f680af13c1008e011825e811f04dc0d440238282023c01189fc811f008c05c808f14ae1ecc52c8eb914a240ec00884dd149d02e6047802314ae1eb452d408f8282023c3a783670716375401180b882bb178c17a410f85fa1b12064d093235902d644c8a448047008c12f40658d06165c4c5877c8047008c68c80230e9e0d9c66780230e9e01943d6903b00220324145815d1d7214a402386dd016a043c50484410711043e0878a2309ba2882087c55b034e133426e845314c502d68d2836720760e2c786831b0e2e1cac4ea8bd72006247405a81db00ba043a0d3c7b7147505765098a2d01c329145448aaa80cb008c68c80650046141c06489f300ca008c81d801101c2069c53540e1901a008a032c0c9145229040f18a0f070a0d5c011903b002215b407083d70ff2215c0328eb90a522ac436e88fc80cb40ec0088a0f070a0f5c3fe88230ff204dc1c58ac70f0a01943de8a6b06361c5c39587b90cde094411540e181922904507802320760044437897b13e5019609b83368047097c11282b105860e2c064828b0e9e14a48d2865d02ba0194070826503ca12cc011834918b1038611282b102ba03241618bbb05ca03840f78ac50ce22a72172c0c90df50576158815d0e9d0b5e3168010856308941b480c9138a157c3ab89cb0c5a004415882d70df629b4242845313262acc38c82e504710b5e31680110192121416b8ac51552137449683d515650b5e06487b3125a04141868a9b08d22ac4298888f01be2492158c62d0022032424282d705621bea16bc2d714850ac629491a50b8e) (ReplayFast.packedGroup 6 0x1e2c0b141878bda32e20b6c0470d120a1445f89310d16058c3448285113622fa052ca770e622922023c689014a22fc02386010d6a05e40c34047814a064c34480a5117e1ac47868657040e0be40b6855706ea011c199817916c217a446942078d12029445f82070c9e190c109865c840f02940c9d1a5032625fc36441b7863a0442052c2070d62193c0db90d5014a25bc37682ad0d16440c14d8162814b02941ba836902c5029605282070caa43548818e6b0d16058c19991b7219d029610380a512de1bb41f88176840f162c8d28162836f180435681791365029605286ad0ee2030a052c96f09f213f40c9884721aa440c2a486f90dda1d9c3ba88b7043608d435880070f2a0cec19c80a500221fdc0db82f11336081c0648420840f139432388ab020e291c06d83cb1d2102962a486b10f2a08d486a80a51fd610842d58207212646b40ed40a590ca001c86a8975014a36cc6d884091505086e0c986ed0df21dd486a910317ee1b242d5896283271abc8d28689032626cc45f41938d5e469435b8f0d02c5061e786816c830332d42a68569127a152c0bc908700d206045484069a3f21ca42aa819103261acc33c86b700d244843bc85bd219604340ec806b2406061c609418186aa152c843854d0ad247e449e8a5f060600440c086af07521c8415e8a1d1406415c40941938e52155426284c30d6619e435b913b23de11b43bc80590b9607620c0c54b210e10d465a856923f224f452f830306f6004454183551406204c1eb856304a21ff430b87c90d8619bc51a8ffd1fca2a120a2c57f0f0e086c2b484f3002224f40888f2509960d5452f830306f6280c40983d721ee09443fd80d50c2e30ac3f48839025e1c240388ecf0ede0c8c3d08339219e06040c981d880df01bc3d7806f0d1224f452f814509e6004408383030726044454880b30f7e0b0c80f82771d8101be49e8a5f028a13cc0088107060604440378a9111fe02cc3df912d026620cc708406f86aa0514279801100de280a0a2ccb5046101be49e8a5f02060c0c2a5813906f615a424c881307ae044412887fb0fd220e416f8a8d0a9a32d422a8617223202f42658145185643dc097872101aa01c43d08339219e105c29690c108e21dec49f832300de064e0c982cf04f6292a16fc251166213347ff809d03ca0dc4108423f8f5e04b2118c21b0197152c8438139127a15a48818529241a4694376845b0826106c29680f901961e34201810d0a6d086e09681b58f5e2a420d7c7af161d04ee0538162819b1db426140a387fa1a5200ed1cf05be01a40dd801c80d315ac03481ab019e043200ec0cd05be01a48e781b5063e06f48909049021a033c1c88983027600740b5856b0aba0e445988323035e058c84288fb0b52233c1b6852d014608fc118841707aa0fe4270821b0259138654384e1151d03368e789190ad60b7c1c5886900d20e748c887a1047e1a0c0668693069a448459e4919a39e0b7c193856b00d2043406791ff03552456899803291ef23dc08449118f6a04b2118c6f704610ebe1b183ae87030de41bd83810456042447448fd9a22257a3e5cca30f9624a247bca890e2d019e033807a91e30b347084485890a091246ec40521ad236e042834c8a0300542ab91a5225a190c638840501f20d6c296433386ea0ccc896878d0a01234e0ea81d7007e236a464ccf7067922fe096816b077e088e111816482830504365423d868e08f2272c4e51f1922be34b8ef691570f2c76e4805820a041c57a4533900a14cc5d3444b88963c6a174c23f05d1113e2058f051d76113a1f8c61508ae179c1f848a58bb23cfa450c779039e1df200fcbd3003e39740918e7c91330c7c15a4891a35a3c02447c60318912236336800710822a5c745486f90de3b6c7c7811f1af921be4378ecf024235c2437c1230256350a272c4e507963a3408d8ed890db2ae453f830314d921ae1b88dbe909f0c5468d48478ace13cc480484382223c94229483397b62d9c0578b0c905f48844a0482b87ca424224ec49d1f2917ee2a485fa8fef2b743fb480d9f32102c6f148058a66040c58944938cc61c2c24947ad8f5a2c943d78b288fef24541e68d7e8fcb2bfc3d38b008f5b1ed43d58b268e13163445b83a882bf02bc7e1815e8deb0d2c4a2467f861a3fb2310c86d16c508be1b1822e8a2730041fb41e98ad20d0c0f281e9159a396a1fdd1191f4a179c1d44205820e054e3108509051d04b6507812d0f5a054c5638785040a00441fd8a7d0f562b1449e8a6b0a3a181438c84dd14810fee1028011020a158c09687ad02c226544f98719132629ac49e8ac509b2178a102c7ad040a29f441583c114d6040c1c1820514fa054c563812d0f5a150c445871913290d6e233846f01e9081610283c114d50816096830906fe054c563835b0f0a09ec3d58ac523fe29040abc1570f79054e10281630a262b143d6837507f600442b384f3120210d429486f90cfe29f4096893d120e29ac0a98a408a270dd4096820514fa0c241bf834f0f5a1bd455880df09c2241c472880d148229ac4c387bd04f6144c0ab46f586ea0fec00887ad09d6081453e812d120e23942a7878f115a2904535843502a71ef40a988a087f7081453e812d0f5a1cb48508ab10ff60ccc41c8ac5135e23945354205814e1eb20a9c7ad0ad20b0c3258a9b0d26)) (q (ReplayFast.packedGroup 6 0x21614a85290ee2140c8d2837502c215d42a482990536190c3018173111e168c193846d0da6430426482db010a0d3214dc8a712690a6686a89350bba271a14ac529234a0dd42ba848908fe0a1645e90ce84f7316c50842739c020474708425f88a62cd408e81211a61092e5e7824b023a049c6a2424d83020092125ce971cc2048469a423d87aa0fe40124239888a0092119c2330d4e1a947b342339f2e1aac7b5423195fe04145e4422d8236048c08f8d368457295c186830917a1088e206904c8437086c35388ae84373b343488ec8842740148ea8244840f15441f941eb871a091c12481eb207a08f20fdc4d91129078614c820c83bf1054240844882eb3ad40ba4181a41e3e320bdc80d081237720b2c5eb02b70fd43fb802482b30a8c012413187560092011c023026205640ad870f0456059422e891082cb05641be815b82620594011815916360c5c158415982ca1d3c098802306260db409c87e103c2056419b907708ba1c5c1288109185e04b20acc1590e1e0604098415982ca04c4011836d02721f8418b823282af129428784a28047055c3d981590e32008c387837d0e360e2c126402382d61ecc0ac87190e9e0e0c098838b064240ec11c90fd11d2008c088866f0ab20944084815b0e2e08ec3fe80af10463844163822c82b3055c19b87b3026205940ef838103da0044083816b07160c843a788e902b2158c0ad8967021204b43fc8757103a03ac38182bb02f6060c0fd872a83db40ec0b541df82ae0cdc098870f06fa06063d383bf025905660b5816502620db464d87170222008c3a787b30262097c05e80af1c220c0c1df822a82af05943d9813116361c3c0ab90bb0c5a1d3c3ab82a90021055e098816516361c3c45f87b5045504c6098816a828b09ec1bf8309069e055a098c131025a088c56b8164826304c4387822302ca0d9c09c8689028a1e9c19b8557199646947f385c724261bbc26387130d0e0a5418c82e8828b1c5c0a287a908760594111874f078200440828ead021227420a2c71702621c3c111874f0f4e0cdc16184690e562a2412f4131826209bc3dc8222826304c4111816506ce1cac66d812d11ee1d3a098c1651256088a037c9550229009603786c5014e0092087c0db0cfd0096098810f13d200946548a90804b292c36280a71406051408789e90262009423c8a86804b04c4362810f13d22f7c61080dd004a0cb41948b4302b2297c4ca871912ce2f8c81d8a8f0ab615945ee4159922e2da44ad825104e62f946178bdc828b05640a2895b062609f41b18131021e27a460682d311fa03545478dcb075e310437b8181030625d20c0c10f13d204c416980890d8a15a4853818d0b3a071411d84210afe26d47224145821e27a4098814501aa30340acd0bb1521051636280a7214e051454781591fea1c2c62581b5152105664ca8363228e1bdc14088e2828b1514381832112be13e461a87830576072c42141318d8a029c0a28a8f02622a443d381810fd63fc454881df02b22a120efc3c114be42d42b28a8482b3051454786c502b22cc40dac7a7025905663f58ff10d962d944da81588303060457741458d8a1fac7f88145036a280a0c0c3bf1619051681d801082631fac7f886c5028a04c40c08011036b1b440da418182621b143f7887103022c3c0a28b0b0a3e2c2427c87eb106a2654853893d0e32297c1258ae9064a01920dac93d14bd060605386c48263051436287ef0fd22a3c09880a7030104c60a28131021e27a42a187a717c20c3426c87cd1619060608789e917c6136444a8105161d051608789e90fde20c41e08a5f20762a3c19e86c50dba1b8c33b8a90826305141e08011028a1b140da810f13d2036c0c0814506b21fbc3e388310fd21b14371830d09b20a74098899502f601c438c87630be209d418c81de836b24f45474181828a14bc0c04085810a10120c0c7eb1fe21b145878b3117ba1b2c5b4414594be1b143f58835132a1c644e78a028277197c2ce406f80de29c2087c6c500de0584538406f828a1a248b387b5151e24f452f81812206292c09d814500de407c087884d0fd2459c26584f909e62a1c3ed8010830306d40a2413b819604ea0a2c145151e0c3c0378a35140606040f68a4b069e1ef440987bb14bd07b68b38145120627a40968a03151e07b454890bb0d1e061454380110552297a0f6c145040d06060378a3522ce04b40a28a8f04a6287486a87ab152105168e5812d008e2a448b38145030106be2b484ba80df01bc8b38b31035e07c47ff81ed06fe0d4410980110436297c42a86d08437459c49e8206842701bc8ff82078f562a3a037c213040e0e448b391cb11fe01bc3e94213a2ce2cc41c8839317ca23fc0b14207a2ce2cc40968207072206bc8b38a83152223fc4f486651509081e8b38b31047d07b61c89167166206bc5868b070f6a1ebc5478b0f03da23fc582866513d106be8b3856916620e443d08719035e084c5a087b50f5e2a3c5a1910323fe24f45978207167d084e8b38b31047e459c1c882911521081e28e8a5e835f459c5728b0d052206ba0c9c65905ad061e0838303121105e628d90b282db15bc50240478d120a1445f8549008e05b4407879282db1a2414288bf008e05b43b483a882db1a2414288bf21aa440c0b68193234a14a40bc81690d7215fc0c387808327) (q (ReplayFast.packedGroup 6 0x19c78d8c9700d60f7c00081270256399c78980531b72102c00e4053818e0114282802701020a9c086401d8026353c0278f19004a019c78d83df02563c4c00e8eff00a600c459580131a9e013c78c812b1e26009401887d10f9e40c48c985b507620ebc78f84d10b06161c75b871d1e410b6e228802280cf004c6a7804f1e320c4c2f883f700d60b6c85e907d113a399c05f80671dfe014c8de91aa80cf004c6a7804f1e32471403342db8be2004c0278d4f1e320c4c1fb85d3212e3c82033c12b1e25004e1d9804f00263c541f38f2a8027019c6dc8f150766013c78c83e71e36004c2ea85d31dfe3c840dd9097077a3c4a009c3b307ce3c6c009804f1e3241f485e8e671146052443f83ad08ea11dc8ac80071e3e3ac415781231e25019e1f0800107663c541f38f1b1e0a40c444f82da8027013c1f082e91e260bbc758801d1dfe126400180131e2a17640338f1c80270b7c1f08499000600041d980131b723c541f3806705ee3c6a009c2df05de3ac41748f1307c21264001804f1e32004c73381d320fa3c6a177c3b3009e3c541f3911107c2126417742e987c2126400180010766013c78c8f1507ce019c78d8f1d05d21d8409485d1074e399c6dc80131d620c1488843e187660f8478a43b387663c521dec1231d610ece8f7804f1e3217841be8f1a85ef0ba41d342df809e136478c42db8d4a0eaa03fc1790c79013e1f182db1e36000435283e51a9e0bdc01184f105b63c6c03f8e23009e3c542d98031200a353c17b82db1e363bfc2ea8b2b077a0eca03fc3e51a9e0bdc01184f100020b6c78d84111dfe0b7c6dc8f150faa01fc758803107f6101c4de42df80020b6c16f8f1a88230f9416d8cb287cb0bdc1f28f1480ff17442ea8f1d00fe3bfa17bc2f705b63c6c1c08d4e85ef106c2088f1505ee275c4c8441b90563c52208c2db1e360cb4000440d806a0b3486142db85b63c52204c14918e50fee87983fa85b70f8c16d800087c715fc01142db87c639a416d43fb8232399a16dc3331a9d0a9e16d82a687f3008c3da812d21aa0fce3d58a9e87e312747c743db82c2008a1ecc6e117f5055651d89e113f629142b1815487ab045c849897687a724340ad43d182c2277a1e7c7830f020dbc3634219843213f44a486bd0c460dbc276435f86c20d7c4ef435186a2204a1e5c56900450f26045863b08210dbe3678524814b008c1e58011079e0f2c00884cf079211d41ba836f014a279a1e7c465099e239452e88eb14010f2e01183c114ba23d44f3868f11fe04b45008391020628cc1e58a73079b157c53a43cb804623fc1c88a3314021a3c09682c30c7d0f2636e86e50dc229241678a80845308a43d143c79f720a747d743b3878e17e21d8c3c707610ebe1e383b2875b0f1c27443ab878e17f2012c3d100490e061e9802486fb0f3c0124369875a00921b3c43f00490cf621b8024866f139c0124333879a0092196c3cb00490ca626b8024862f1354012431387b6009217cc3d900490bc62f9802483ff04d40ff408784c6021a109d059042506be13881ae85d33c5c22540cb808e032a172c5d51229057e2b2815e811f159404742df8796113a16bc36311310b4e03483fa80af015c45242d18d5a14c20d2c27103490b3e4168022859315ac2ae42a3868a10a2144c8c5004507b68818022810f0e44043414ba12242e411e4095802e107a034c729207615ac04a81ed09e610e48ff91fd06860d14151854b00d232d426d814b1e9a252c01280cb0e2a1df43bc88a10bba24740e986870e5e4884096874b05120b2431b8f7523ce12dc3c6801885931ebc50d4289817a0a24162c0b514250a2671f84df156901a60f682a30a9647f419c834123fe10e4279893d0ad601a41628529234a14dc06585f505121be4120891d08de144a034c1ed0ad613cc151854b0b0224f4168848700d10b160f691ff087213cc04a8729058a009430d877902961c92162c1ed0ad613cc151854b0b020f1c22d42b19362479a156c12d14921ebc52d42a3a076058a0a5c1ed23fa0d148ff84390ad61ca427785450296119c4a5882e853b0f24012429b886614442174095812a008a0e2d13908ce30420c8cf671eda1a747b540958ad61ca449e84f3038a025428c8580812b1ca427981c5144a064430d843923fa0ce41a091ff0ad613cc22d85471296302c19187d70c0e1df448e80590e0618a4212809518ee45fa14cc2990536387c1628e4885370b1c4784299859238ea0e2d1fd06720d04279819123fe10e481d8729038a0c8c3eb82b5123a03040e5874b1811071619187d7038a0ad214ac4df00490a3e06d838302060a3c28485a4851f0c34464828f0e86222a142c7231415097e25f852c845b031c30d822d064a05846508a5311e508b627e83f7018e425c0358781063604320c0c36d02c505ce12f822d08a500fe2a489330aea0dd42948771052a00fc1f185e10c3a143417283e30bc2433c3c6905a81d323e4184830f14b1021654e830f14e500fe14a85290ee246942a489330aea00fc27886190c12021433391550b421894074852c810b152429491a5132e43041ba82850a9246943258b5b02e500fe8d285290ee2060414a85030a9224cc2ba8085007e01e44e391a50c3a195c286850083031ab446640858afe05841ba85290ee20094042818111ca21b20b9cdcd0809) (ReplayFast.packedGroup 6 0x5c24c85910b5a23540bf828b0dbe1b940fb82150972163425a85731bea033415541f78bb610320facd551a96367c6c9803d0b1a08542ed86cd006a0b344088815206241c444283b702fe1b9438f405781b216b40128d551ab6352c6cf803d043a11dc1db885110b202fc00487c500ae00d403e805102fe367410a8d1d1a760a2c5b98799096a45b415581f18a8a008a0e7c01900a6004c0e9860d0c26031473885c107c610420b3c60d00260316350812c80a7008c029861302ce009400985c51e6217040e983b904c2201c45481f50b8603147dc41678026074c2e285c10b8616b46a88d831b0200f4130880b20e6059c6be847704b9059e00c80e38afe0064306861308bd03160fd86a10af1014e2bf80198026074c20585c50b8200041d980191f56220c40180bf00a500660b391230032132c20585c10c26163c06280e30762066e08c8e9a81c7102c0de81672246031400c85c50766000400985c30c2618442d6888303ea202c83981fb076e11d428184af01c611ec0fb40e39cf2398446f8e9e818b059c00c85c50816074c1d98001002617042e18d8b1b1a34d46a2888303ea0a5c23d80c5101223043f1819b208a038a0b3c5c50816074c1d98001002606f40e785c10b86184c2d681f102ce362c6c3888308ee202c839825d876e07ee0cd802282cf03c40128fc70d420eba078cd7b004a3e9a029cd7b0c2618342e0840b0b8a0ecc0008013037a014c7ab40198032170420580130c1a04b43508faa80a748c40fd894b042e3eac350825c8033184c308918522461704309858f0032108485c905b0b1a008c46c8408803300642e281cf0b82170c306833f069600143cb820d1381006630985910b1e106a009c1cf03a6102c30986110026014c6618f771ac63dbc8918ec5023239fc8c2841f039e074c309801300a6102c7bb85c31ac63dbc8918ec5023239fc2e0858f0842052485c905b012a31cc18f84f502cd004e2e281cf03a6184c1f18013204600640e783e303a6171430980130b86163c82d8023217213d4005801701e205842034415a17212b42c6881a8027004c7b844078b8a073c0e985c10b861834309861100263e0c7bf802301861e24125c12d082a2b22111ca7f1486095c09641f782323baa0f8cd8d004a3f2a0cdc407037a073c0e9840b0b8a170430686130c22116c00081f703e20154619819b100602fc2fd8223083e092c20c894b180e063c1b2836b064d092e2c8858f2172416c8118015080a435c459824a883f16442c780531eee3dbc20dd0b920b636ac86b42238c26183420581cf03ee17ec619840708b6163c2a585451362416c7b786130c1a101c22d85c303a6163c0e78c331362416c11185c5081600040f8819b100602fc0de85c10c2210644a58c0706d62a5a20ccd7b03f648c47ab41f78b8a101c22d81310b82170c2c781f70186101c4e041f79f5642e482d84f518e207dc51144158f6a2a02208cd29004a39521d7c3af1b0e3d740fa825d0b0a08747e48e271ca1102e2e085c30c26184401180c308160d9c55583670f4e2aa2205c60d02590fee5fa87ab178d0f9e1998d8086a30d44199832d1aed0d466b983811f2d0cbe1998ee683f70ccc7d6410f820a158c26c810f01b60c340fd85e3065e1f9c3a08dfe85ef0c3c1a842a585ee13f42109039047a261415242f7884240d4373898507fe446417b80588447088c7d743e59f9e0ccc6cc43e1865a0e046c543c9916e3e943d243c5878a364c1be8d98878b0e040128fd4877b236c29643b99b0200947da43b3807a0002111c3331b0505ee406822302f508a611487a087633f1c7d58f551dd10ebe0298f7706663592173cd13078a0b9a1d6c2a70d910e9e1be8fbc862715042dd8e2b07910bde2e0815a85df3dcc1be8f7085d30ce48d742df87561e7c44388a284b7251c12d41eb8632067c0f542a788ae008a149c4670de9033e0678c0082df0e340f28c1e82a30a4c74e412b9ce21acc124409d813a058a093c6db00b104861be8d9a8227251c0f28484821b39341be8e4e81ef0df46f340cd8106044a050c829059d013e43986790035004e00e90b9003a014c02783370026408c0868019004a178482d800b0b7e00f489d8d59204634fc6b480171ce205bc05080cd1ade04846b68773055e03dc8d2866c819b3564691876d11a21acc6b58249044e1bec5ba845502622db2050c0250b7e00f489d8d59204634fc6b48c0f02de16442e18d6d08ee033409080a11add048623b82cd0bb61b3441288b9206243bc44b8633076d03366b48c331a2a103c0fc8b45169a148c4f180cc8143178482d800b002a044c8b6841902a20282089c4150809043619b801d00a600948118c0f01021db425c810d1ce2303c2f0905b002a44ec089916d0a8a1162089cd230e9a092413d410d8eda119c62a8c510b861b3c1ff888f11a1020646c802280cf254c011404f803a013c029c29d004a358a027d0b90bc2170435c80690c3900760128d608027013c78c801d066e00740278f190de6019c009804f07ee004c6a7804f1e3204ac78981211d62049c73380531e3e0abc1dc4067809e3c640098d4f02423ac40938e67018e04ac78980671e4212f4171811280cf013c78c87470039014e00e804f0ea63c6200ec0131a9e0074758804f02423c6200ecf15009e3c640098d4f004a))))) (q (q (q (ReplayFast.packedGroup 6 0x2165398085061207b4526412f940a27ac085c0230a960dec0fb8a9f03fe004408586bb0ff60c0c3d587e90f5e2a74096848700560ca4097861700e20f4a0ffc1f7153e01a40ff41f7804623fc1c88a3703ea0044347806903ed07d6181802321423fc4424824f143e435409682570f7a29341fc81f4828323d450280231662058405389eb077e05020ffc7ab153907ee3d78a9e83ef04b40f5c7b51539077e63991b682cf00a4004839111a2059c3ce418980462cc451984d914020414788900914ba1fec08a887b0e32055a0b5cbf7079d05560a28a1b145605540a281631456051450d8023016e00443478910828b008c0a280a71459051651580b70022008c0a28a2302c20f044ef835f1432196c4fc4145816e004451589f90046254c01581b4816f28ac05b8a1b028a288c0118161014e277c1ec8a2c828b28ac05b8a1b0046051409680a70f4e28b2014c0090051051651580b71436051450b802304ea256c24c8569214e2cc41d088b7142a288405e870713f2044447040b7945602dc0aac7ab145902de05b8a1714561ed485d812d1446117450c82a913f102de0fb8a2d1456008c05b815502d6239c50c416b86f625820aac83b0ffe42844fc40b79456136418589df016e286438d8204828b008c1e88359021e27e205bc9df14561eac43a8a2d144602dc48840ef94c602bc51840a3953e27dc0458a2c805700ac5988689117e00ac598868102d609b40f5402b804600ac051816101de01a4347815481df0514011857f0056028c0b082a700220ca453a8a3906fe42847f8884903123e2c12780d514424354427825501dd0626181830f14c624f45544145804615fc011802b014605841538a751472293c1848189002201a41e08aa9064e298c19b8cd702890626184834f0ad2204c1298a2121aa2aac3c287ab0c0a2aa46238a6282fb040c19b8f4e814709741bf80a3129e1b2c1eb81fe8147097401580230ad2115415384350ffa1fec3e4887b014628dc1fe817d002201a434781de82fb1594194810502ae3d8c21540a384ba00ac01180bd08aa0a9c05780a302fa243400883290afe39320bec0690d1e0fcc54e40a3815e1fec41c87fd0f920974011802b02c215a421a80a3033207ec33787190022006c034868f10da087c537810302fa062210fcff110921fec41c835519621eac10f91d114d909762b280230056058422a843515be28cc53987fd015e0ff43e4842c805700ac0b141ff80220f0451841fb8ac602bc1fe842c83ef1eac51541f583da2a720f0ca3303bf290c0e7c7ab1489055653a80ef955202d63d58aaa805700ac01189950e32429c33780a708aa0a9c21a80b500220ca40aa838512ce03ba05ac43500461154853866f0056029c03483c1077e02d2077ca9501462a8205ac1df028216bc0518a3b148628bc1808a30811b15142b48467172a13ac2de87050bfe101427a800d0e1603ba015c3bf086a008c22a90a70cde077c2a286af071609d40538569026e00ac05a81cf0f0a150c0fa856507fa028c1898a2f142a0d94046805505f632a40f087eb0b121bd20fac5430a8a0e2c13a8569149e28e41c281ff14420d94046805505f607da015c43500461154853866f03be1514357838b04ea029c2b4802b06ca023402a82fb028215040fa8a4f147207de4bd81e1052600420fac5410aca0ff40518431145e33e443141419526293451b8141153d00ae21a802308aa429c33781df005607d45498a370d961ff43e4829a83eb0fa404580a31441077e4f589e1014627b20e7ca93015e28da0afc10302bd06f684f815683730a741be8f7882ff11fc29441678bba252c30e414980da0b9a071c3bd04bd031631a812c81870f9c7d540578cda2a5c7c940539f7a0cb47d54051874e3ed2017c4f90f05005e0128d9e8013102c00485c10c1a184c0118017037244ec7d580c51edd002600481bf002e008a00cc3391ea50026011857f0c2600bc89d80090b82170c30686110032030c1dc878900a22ff43a987551f1d0146309802f227617042e180c3003206e400486110d421e247b28755159100c619b827a805f18342c780090c22184c59b912b002f18340968611005e1e9c3d7801714fd00be2e085c3018618343088017049500667dc80251b05005e00485c50c1a184c853894b04d231bc0ea883f05d1004e1748c6e8013059c0e780530032004c0de81d30b8a17042e186130b1e42e482d902303f6005c02b802f043a0022017c5c102ce00640de80e31ebd002630985c30b8217140e981bd0026006402981cf02ce42e481181fb0b1e416c00b8057002a126406c85ad03ea00247ef8efb1ea216342568215156e0b340f9802f023237e41458eab03be22ca004c5ad0c26170c2e085c503a6014c0b3902303f642e424c81bd002600640e7858f20b6005c02b81f5006200241db885110b202fc3e285cf0bb608542c68f4900a223540bf8ea11bea0a2c0a480948013184430985c30b8217140e981bd0026006402981cf02ce42e481181fb0b1e416c00b805708ea00248c18ef0801311ec23a85ad0c26170c2e085c503a6014c0b3902303f642e424c81bd002600640e7858f20b6005c02b81f5006200240fb8f491ce6163420a878d042a0c541668a30801311d440180bf001200d403e82150b1a15cc2048df483ef11d4018858f20b6) (ReplayFast.packedGroup 6 0x5cc0f38110812f008c09d83710272033a024c0230226159c04b805700fe04ec1ed83710a96160402488bb04c6008c09d837107b607ec03f8057012e044c2a585670b02012489080c7049204cc45881ff06ae219a099c3db06e246341ad9017031e189a024c0230ace07941428173231a04cc131820b0422405c12480490d320572099ca3d02e601240ff8e7102b9031e011826708ae04cc45d881902e6031c0ae41338046115c133826b03ca251c124820d10ce134a089c13b0222025c02b807f06e204e40b98023019f13748bb89a6812f008c02b807f04c6025c45880cf0226307426641138c36185c22d4097812e015c067c8ef0045025e01180cf0c36115c228802300fe098c60e809700ae07ec1ed83710a9604e48c68577202e189c5fc866304921894296835b23aa0562067c3db0276098c04b805700fe0dc40f2918d0416405c0e48159018e116c0c7835b09c5031e0118577231a044c27188bb12260d6c2614057804615fc03f81fb02760f6c06386f1064e033c0998143004613ac02b84af09b9050e4588371027204444dd80851246050a099c023064e1bc409940cf804604ec1ed80c7064e1bc40fd80cf026713c427b801101eb19b40888a970e0e3b5a067c13b07b6031c19386f104c601fc0fd8371019e0a340d18b36819f0d448c68023202e0b448fa40c7804601fc063876f09b9031e0ff80230ed6137203fc02300fe04ec1ed809704c6031c27e84f107d613dc1f7832703ae07ec09d811107b600441b881e5019e03d41c88bea819f008c19386f106e2433c10486c9019e3b040c882fe819f19b454b8ed71f363e8c35182fe818f098c04b81e5018d01fe131837103ca01fc51e8c57040901fe04b81e500fe031e8ae820480ff072c0e38133012e0f6c03f80110276031c1b881e5027201d403d80cf040b0e4412240cf83ca090c84e834d135a1dfc067413383ca09240998246819f1bc41f8407f804604ec063854b0ace01fc020835b098227342c0407f84c6008c1b890cf0a96315c45885670276031c0f28139049209148848341189a14b4236802300c201d406781c700fe308c4a3845a819f008c124807f08b6219c4bc825a818f008c1b88111019e30041318567018e4274867814f04910576011856702ba05cc7f480f483ff098c0ee413b827607ee0118371120d07de0a1808482b30fdc0ac418f8046152c09c84131b9104ee09c81e5071a0dc4841818f027633ba0f5c0090c39079e1c8869e803b00747b8416b8c0610f20b0c70b06dd057e13883ac82bb11bc31e4143847204b20a0c29d000104fe097815d0c3904be00488d08217323c2a986c881b706d4046c0db011a029c0118b31017a042c4ff8a0906020efc4fe410b80462cc41b083bf027e210454b866d000e381c085828f01dd042e523865b14a1023601180a7010a1504046802b12a60044088810509b20f7401189530a8a02142b490a70716265433c83a11126451c1b786d70daa042c19e83bf149d042e6418eeb01c61d541ce8ed0811b008c2a28275014e04fc0428569214e0e2c4ca867d0cf20e84503833d07fa0c4c0aa836500aa023444991470b4e1b5c0f3834c81b7008c053808514da15a48538b310cde290c55483fd01b60e8419e815f1421036e0538aa9156625cc50840a782ae008c05384f91d72151408580850a8204d44ff8a6f214e01a40178011148e158c4bd80db028628c43fa859714c6452c28b40a7821e04b40858023010a04bc0ab8a65148e24dc0538a6e825f008c49e81ed0046042c5328a6f13fe11e43f58877132a01a438c80110e0e158c5b1410f8216008c0428275025e0504087895b02c10506097810b010a05040ab8161826229920abc93d004505060978275008e042c01184fd0c2a1af431881410636250c33587828283299452387cb14dd04be0118545090e011c0858085025e1bfc0a081571426281c4ff83fd067a250c18989f882af008c27c82750056185c0b5414180461da44ca412f804613e41928700821f09d419084fd17060862085c0850046029c085810f025e284c4fe8efd1a3227e2097c0850a82042c0878a0900d2004401184f913fa142c46488450651043e03480110706042c0428541217e0f5c3fc87ed0b76346450b410b80d2004401189950e32029c1c98085005e042c1128a130706259a085c38b004623a413a812d06420d8c0348011132a1c640858a0908f21fc440f8d1902120d744fc402f8642429c2b4870310ba00bc30d886682170d8408383830ac61b4486487f90ff60354465887b18761b7415c8279193e1ec40ab4085804628140428a4d021629cc1ed89eb0ad2029c1c58995153e043c54e8321127a01a447482bf14c2004429983830ac619848648a9501aa1c0c42e849503a200ba087c023021629cc0538a9f07b627ac3d381608217042c4f58141025a07ac08589eb028204b40428a4d03da07ea085ca050046043c54e893d02162982087c085149a008c1b68a050216298447283f2810b04bc5398085140a008c08789eb021629841c788ff07e505860a0812c825f008c0b089eb021f0214502828f14c20d6408787ba810b04bc54f808503eb029c0114085940a29cc0978a9f010a2a74011893d00d2298400881f51e4e194c51b412f953a2814011893d00d22984008856308fa27ac097816114e5)) (q (ReplayFast.packedGroup 6 0xffc20080590776009a053c0a7017104ae0ff8191029d02060408e8c823b208408882832135030e1758381065d02c60da8a12815b0f2c11440479f1a0cb47c8403b9e5e1b1a00bc0170186005c1f183b8806304c45504017802e0f141f1801707c20f92010c05903f6008419e89db06820d1c1cd40218cea1fca00bd069002e04cc0688143027602144d88021053a047200bc03b028241a400585e110a644ec05686b30d7e0f8c09584110162005c49991a50f2a086402389b10916055401881b0816342e425a829a802f1784429841120d2005485c81ff204644ec06c84c30a5a101416980850262005c1ad824505ba0acc15781d4802f16442d08a3b15661c341108753002d02b68348015217207fc06c814f0b1a435c2028629053500ee0a09069217207fc2f08853204644ec0ae82250842019c2c6840900760ccc0cd8ee8807708540338409009a34a46ad8d4b1a76176c166803b13220f0416886b51ad208745aa80b1015a2b9a0a0c5e105a607aa090c00b002a4694161809e823b00946c54081865a3a42021cfc100860cb47d8404380860f8c7dd40438102010c1be8fc080870094040812107ba0204265829500c20f9c8d68079236e010c0ce81c5025207240e6811d1122085411382010282083c0dc81f918560bf2100c9d70d860802113c42102ba479c100c3e9025904761ee8081099601848db81c5023a089c25b81290392073403c800d03fe18c412a80050402044c296814f08261652113c37d1df1083e0a0832103710806265808100c246dc0e28129039207348d6819d00f2010c1f38163026621ac1f5861f0dce057413581b902810726040837d1f4107161be8ea8833b0df46fb4081833a080403581c5010242e20e2c20100d617840e484cb038a00946a6829d023a048c6c78d3d1af205743c6832303d50806834819c8393132c0e983291cd2072402e84c5002107268db8f9502523a520e2c2011cd2072401281c506663f320e2c085040239c485c81ff08b6219c89d81c50d7e38dc1248131147507261008d97053a363c85c82011ce234ac6cb82950bc2408c0408d4d023a048c69e8d790392355c22d886720b644ec35c86bf1b4610246ae8215041e092468f822703f22cb2100cfbb033b06740128d84833b074c7ca812302523b8c8b08e9481ff17742e08091233503f61948eda816302c407e80ff040102c60b887c30f82205c3ef819d020602c21f4c3f107d20fba1f8c3f107d23e121f8c3e90d2e3f8a1f7c6a70d223e221f5d13b23de07621f4c68d0d421a6c7c343c7828614b21dbc5dd03d50ece0cb829a867b1dc433641278ee2182c093418994fe062452443119f5e0cb47df41cf839e28ca175cd45065a3522160c74b04ee0bba063c0c71efa00946b341b9866e0a540dc81f31699003e01e800f076e00440ff82bba10a053a01ec33d0109003e1c983b7002207fc078802f03a6072c0e8836f00020f9c0a7851b022604cc613808717b201748b089a500f20aec04d803d078e003c7a38809107a0bac89083a305820d941888f3d07650f9e0ff81f118510ede1948fa6805f0edc01743d99c6e28e2078c0f1053a0f646be43dd865200421ecc33301e102461e583010121095e12b89fa82a30f647c8409b813605421ecc37d1f1d0f3e3ae85b7079d0f5e210802101090ede1db829d1f510f4e0ff814e87a33b6c08d8e8e879f1a6c17243bd877a1d7c63a43bd9be61d746ef43b786fa00ba0c5c18b0012076a05cc0b913b90d9e1b3812c876737c46f687591bb90ec6042812d087629d2121c243075f04b43d7824a875b1eb41d4c7e516050e9e0ff81eb025e31721d0c5c7206d0e36233835a86ff07ac0978b4886df3e3c14e8f8c805f3e9c1968fb2804700bc011435fa066008a037c06f00450a96152802286bb439c011404f809e008a1adc5ff004508b6116802284d709ac011403f807e008a1acd03500450d5e7a5802286ab1244011434d90e6008a1a5c8ed0045064e0c98022835f06bc011417982f2008a065c0cb00450cfe38480228673217401142d385a6008a190c847004507a60f48022863723fc011430b9202008a180c4cd00450ba6324802285cf141c01142d189ba008a163c54d00450a4614880228557136c011429b8752008a14bc90d00450a4e4728022851b241c01142858f7e008a13cd087004509b6347802284cf0e840114261a3ea008a12fc8fb00450976598802284b732d40114255932a008a123c5ef0045091627a8022848722b401142398cee008a112c44d0045045608a8022843f162c0114219a1aa008a079c0f3004508368a380228417443c0114209a14e008a102d039004507fe2b3802283f713ac01141e789f2008a0d1c4f7004506862798022832313c4011418f89fa008a0aec4550045053e2c08022828715f4011413b8af6008a099c54b0045044e2a4802281a3151c01140cf858e2e32063c37d0702359204bc575004502461c880288117008c2a385dd123a3fac343408792ae008a03fc08b13cd015e72d80228093008c59880230092067c1b88139134e034402b90cf23ea008c2b4814e80af008c02b813906e2269c1c88569120e01240d08263033e07945f591770122189c84a4057804604e41b889a70ad201240cf8087116245dc84a404982760f6c024832700ae01fc0ff8009012e) (q (ReplayFast.packedGroup 6 0xb4153827102d60af4318800503060dac05b819101260f2c0a08057015a403c45e918d218240fa02bc3cb06861bd436a8056811702dc0c8801104ba18642658093005a0f2c133814101c6022c5ff861f01ea0a6c08a80570d6230e41bc903f05f603540c740f5805a038c045861f0796099c0a08bff204e02dc0c880930e7a0c5413e8181056d022e05b81910022186404982a70116117433e816b02220a6c2f5815b039a03be0a0886d0e0e3b3a071c619016e06440168141054e1724071808b0cfa05ac14d81c302c9038e1e5804f204e187c87f873d0535034e1838b9d15e2259c5cf407380e607f459040b7854e0f2c0a7908501270efc1ed83cb04ce21041e5826707b6001c12e802d028209540fa83a104121ab413a83930d122a5c05e8ea71d06381c13d8e930eb63acc7518e7b03224012016c6190059023e153812b0dd6421202cc25d017900b602c820b005a023c153805902f60212047c059054e1b240a18191002209d41e5826704ba0504436811504161c6404280e906be024c0478a01061e2842047c465020a158c5b1887d100242845408a33011e29d2049cab3061e29da02cc2a70d92012c15386c904ea09740af86c1084600b40a181910022094433e86790cde0f2c13381410266469405e918d029a03bc04980590b260d3408880e30502405415a81ad01a60a6405b8a6d14f20bdc52e40d384f60b143d580b7039e29e48718a7480b301d412e80bd00220f2c1338141054e01641fa85ad200a01ac0ed818b1e8a03943448099152e396471c8e1d0eba0b9204cca971c8d024e04c8093029a469403d893f01a601641fa81c30b9a065433640d38b2611c4143834d01a503be00883cb2212420429691d70806045486086d90572038e37880f4805b0a9c364802d234a012a016c0e3054e1b2413a86c104ba050413884231b4a012c0a6802d064e0b6408a402d854e1b2407181410796099c360814303220044138804b029a09d48c6825d1b4a108c0e681c1017a1a241458315045204443cd819b005a09ec38d80ef14f100b608c802d1a4203ec69341199bfa381407dc74500e500b608c802d1c36382c70c85b90e8a03ea0cdc0bd0336382470f81191a55066e13d82c50f5629dc24f8a7882930c541bb82d881c70a9c36481430322132c13a83cb04ce05040e08149234a082c071804f062a2b3a072c27b058a1eac0c440e3826604e417d801107960c9c1b6825f01aa0394150818f06f2015c8eb80e2831f3e2c53c4149854e012c3644143854e1b2413a83cb0575050615380010c2a01a416387dc822f0ed455540fb9cde0eaa073c6b300560824500407f810a01fc50d40c383fe15b205fc38d06ba45840ac40a18f56280204dc0470eaa0c42045c0a106bd00ee000830a807307d40b140358ba617dc8698034800306840c7833f0001005e0e68061007500060c783e300021ddc0ad80170102022c3ba83110ede1cfc23d8fc10d9a00e404583e300021ddc0ad81c71e65022e00087770eea0f8c0c783110b62056c04586890ede068439f832d1f62174c2fb889d017e06ec7ab8035036e02a2045c001050a063c0d0833f01160f8c000877702b5024608b8d4281170f8c0008777031e0684008808b063a0c940548105020e050a00bc001031e079c1918016811700040c781a1063a266a000c3e30002063c30b809b0ed60024048808b053500060c7800105a6056a000c18f034220ac0008127015102e606e80808003068441581a1031e026c00081e7008e046c040801703da039c02f84090022108408281070172055c06180ce817303ec05c870681cf063c023811b236e0202067c2ff1762040c58f409b831e068419f818f02820f8c04d81491d9e066c073876b0002079c30b81bf03ee0bd477680cf1d7d066e073839503a23b0a0a4c18f0342079c00881050292282204dc3e3031e05040d0801101363b6408281e71412063c0d081498262055c299409b807a026c0828a06828729ac061c0c3066105060d081570221049e0ab899a823b3b7c7708e130f120b1208bcedd05f23b62076c10701871ebc57e40178f1a46da000c0ed002e00041f1818f022e030a076c0ed0342063c85c4117802e00041f1818f03ce045c11c81ed0ee20d4408d811f023a26ec1968d38823b0f6c003411783420044383818f034203b40f38149069103b600b83e3022e056a073ced90666350a00bc18f0342079c07683db03be01b400b84970396039a00bc017022f1dac12a40178342063c076806d03ce0f6c0ef83e3002d01b603088c700da06ca076c3db0342063c0e881e703be20ac073c00107c6063c0408047023602a676c809b865a3b7200bc841010100060d0818f20ce0f6c1f1818f0342079c08b811101520e1c08e815b0ee2372c0d0818f02220e1c08e83db03ce045c05480e701da07dc66a83e3031e056c126877123ee08e40008669013613ec00b40ed834204441c383e3031e09d466d833b2136185c0ad40e7834204441c383db07c6063c073827519b6250c19d83d521360d64210815b0a4e0ffc19a8601024d039e0d0811107c633540d083db031e0f5415282390ae21dc40ad40b9866a0bd2013c2770e96031a012c2450dee119c0fd81f11186039c49780ed03fe0b6c0ae8c29074e0564013852d01720e040128cfc817330641be8c16804f) (ReplayFast.packedGroup 6 0x2413a82091bb60c1c1868679052e291c39a888f005d00263af874900120974187830700ad00260018297001200ba02bcb9f16a60cc457881bd201100261e58009009d01463a48255061e0c1c1e580030f3a045433e8b9f022244641988ee2809b188429e40438082385c721811b1c0501061398129024637f201bd067005e00240e98037015900e63838010806f055c09f403387b6056401880690196055c008811106523b6c082833101da033a017c02f07c6004400ac329005e0564833803300563a3c76d80150236041c082815106320c941ce8399048e025a00ac02f02b2419c76d80331d1e0054128802b02c604143838037075a0dd4149403782b20c740a8878102363b6c02b82ed036500ce00a802f00560044019815922c20ca476d8105236e09441ed812d0e0e280412b825902de27e2019c159236e02540b1822f002b00bc01c8043002201741948159236e017c8b081cd02a23ecc76d801500663d6200ac159039a05447d991b7002a010401b80f71bd601440ac91b700be0f3c7ac4037902e05648db805b021a017c026807d1eb200dc0b881010f850176008804302b200e419481cd02a2419c1e840478d9e0832021c3e3005d00e601783e305dd00be01780010a06056c01c906701520174008815302c604140a48a1102863ea4021812b0351010e017800102b61d743a28751008e010c18881cd062a1b3c36486c7021617940bb405d82b600bc83380a90072000402e8073002204141d683cb00360e3c148900302c501ce02e8039005e0004281815b20ce335418c80a91cd6011c1ed814d02363094040848901350176017800102b6266c05480cf00e61ed40d480110002041408381f5012d00e6008802f02b6419c054805d0002041c08280390f5a025c1d483db041209542f28cd50192108441f81ef2335025e06780730f4e2bf201cc02f02b6025c000850301de00e41d280f881df0b0c8d681210192105c09c817e81430324037c27103250176015806f235a016c0ae805d0152054c077801102c644b412e80a082bb393c1968e4a814309ec1628105014101be0a980ef005600bc281815d0fb201bc077802b0de20c9c023415d82c6054e015801104ea2fdc83380a902a619ec1a6870682a7004401590670152054c1ed8bd882a7041401583db029a05b466a8706829b37941968de88293086429483751cd6081a0a1c03d005904ae03987ab13562c8a087c2db021d04663d3824a821f034409540fd8056107207dcfa50b1a0f4a078c00104f1035e13a831f088609d41b183a30682125c62081cb22021072007c00f0059033630d83010d0a1a0c2cf8b8f0382173205ac21b016a02e605c86a10d4e3bd205ccecb0d363b2205ac3cb026600ac5fc866923b6188c8cd81e906e212cc10880cd00924634249827e81270f2c38891db01b24882018c12f076e0a6a016c0d7016a00c407d873f0056024c104825503ea140c625858d077e002405c866d005a0c4205cc02b016a00c406b80fb0e7e024c2818209189609542c683db077e00240038b9101722b4a06bc0b5077e293c05a82550e3200ac03383db0062068c14b8011099603ec18680f101ae054c5658f1115a903c61e5802b009e0c64004804681af201406b40b581e2058c89680b481e302d407880fb043209744f68a75010a28844878a3881e302d410c80fb04ba09b451c8a75140e2884008825305ed02d607d80b514e900c600180f103fe0894015806700620212078c02b01f603f485c825b01e2074c0e881bf066e0dbc41f810f07b6004c5ec83d7123a0f62087c0fb061e29d207ec02b047a424401740fb955203d603480f481df0504000802b01dd03d60a080010056052c077c617005d03a60f6800681cf34941998e4a81cb00ac22d40358e8a00d202bc32900ba3b6a015c25d00ae00ac07283db140103960158393054e02dc5088a6700ae0a9c10c8169030a09b48128011052e04443838ec2816f000403482d302ae02b6008808f82221c1c07e40578056058c0ae8085140e0ff44ee8057086a029c04782c5011a0c4c66a8154811f057404289dd0a82281c1fe84350432087c0b6884b20bd015e02b80bd02ba0a9c0b18275005627ec4ee810f14220cdc047816d0432284c04683c1052d023e153913b02ba0f8c6d482b11c6d01ee0fd83e680af02f415383e302c604341c980e6805b1b943718bf280070504153802d0126015c047807b064e000c31883cb00361ac4002804f0c9e06bc08a825d04060522001c05701260504153808f00f60c9c30c802d0796013c12e80bd00361ac408a82e10b92076400182e30b8e193c0d7801104ce2a5c0aa8189015a022c72040ada04a07cc0828db4811f4214095407b805a01ec358829b0796006c02b809304ce05046308163011e19b400886f104ba02b2047c5292426168a03dc61900ae024c01682a70d8e02dc0eb896303ba17240d78075011e044403d80ef002102de12e83cb054e02dc0c883c102f206aa05bc619054e1b1c12e8011200a02dc41383f4816f097402b8093005a0f2c1338141009e193c2e380e9015b02f4072809880af02dc0c88093005a0f2c133825d0282004402b86510cb21954027886d02aa29e405680e395521ba453f40ad839e40247f88849049e127c53b4057816e04ec02b408b84f61eac16240578116)))) (q (q (ReplayFast.packedGroup 6 0x24c005807f17b211d401580df012a014c089830b011e01bc8f7806100e2166403c8c03001a2372037c02b029a13fc79e405380fe0374049809513be01bc0058bd908ea03d4015902b17fe47bc029814d010a18ec051409580de024c005807f17b211d40ef80f504320694336912703060b5c0b1406f80fe037c049800b17b211d40ef806f04e22e1c098844680df11d4015802d00fe00f4049800b17b2077c4d48f3d059e035c037407f801601fc8f78dfb0bce0a6a03fc02b0126002c05084210ca20d643128099005d01c68f580fc80df03d40518c250f5601fa005c09308ea002c016806f007a023c04a8071010602665ca8162812b024c025406f805608f2005c3cb012611d4015823d02b604ec04784a9012a14ac89d809923ce48840058dab00de424c21086b103ba07640b1831f1e8502661e5802b02b608f423a808f095e1e7204ac15b047a025467990d6812b435c1c08c14812711d40118051879600ac185826d011d005e0e98016804b0094028408b83f602fa041c02b0cf501ee1a9818680ef07ec2a740758002024a023c007008d01ce35680fe80e300ac5fb40658b2e098202fc0d11fd501460fd838c809f0f2c00183c1009e18341c78043879200ba020c0010ef900fe00087808073034421240238796007c1ed81330056053c000850300720f0412e886d03c200fc01680bd0d96017c01187fb116a1fa40aa80e3053e2974081817d00e2010425880e680830ccc70a403f87b6007c042803f026229da01fc3cb003e0214099802b029e000401f8131156500fe042801f0f5604c455a403987b629e2011c66d0de20c9c04c401f879604e401f81fb004600b401e890b052e007a011c03f03f60a5c896803f03f6004400084cb00720f6c016804304ba02f402080231a49010e00880010996419c41f802d225a0f6c12e8041020a384c011cc5b004601ca020ca010046284201fc3cb026600ac0a740398056019c1e581330056053c14b8071027200ac01c912d007e056a01cc02d003e00f400080110652097401c8023017a00b403883db005601f4073403984ba02f40008071005609ec0734023861e1eac5098a45034e3e2c14f80d51162055200fc02d00020f6c015825d017a392c045807c802b03747f74007864a055c05680690796000400a834b003e001c05e833900563ae40f8815704aa2e3c104838b0e42065c0c6861b004618ac3c180850072010409682c5017218d41cf80d90a424882020c3cb03e2010c62184832441005612a80510022010400087651f4a0052028c00700821c0c00083db08ce01ec061809502e5010603480010efa3e9443783cb000e00043be87830bbe0ce40158050803f001c00080650411001e00080a90f020afc03483cb0002027c1a580a9000e05cc03b8e6d0f020f6c182801f19d243c411b840301060f1a00fcd190796027c000800702e601d4054878120820d2c0a0873f072607d41048011010a19a4020801f05bd01066f4840f0935007e1e580070002027c1a5815707b61a9c00f870704d208ec0538040800f0f2c00080a90f021e0c04f834b02ae0f6c0038c7305aa0acc42f90f51796076c13788f301760f2c116809b00020d2c0a083db00d2004482080c5015e0212062c3db014d02be3348da70e0e028c0628e1a8153186c04fc3db013e185c05481df18e6055c82480010c0e01a41e1886e815302a40ab80ad80d20442054c09f000205cc303806900a1027e000878100d23e9401740418082385a04dc3db1d7203a2009c269033e004a04bc48d05d211ac650409380b61e0a047c0010a05021e5368103142101f65008073815e28ca02fc27b015e073a02ec06907b9016e169805b00d200ba02dc069063a000400890b9011d01462208036800b00140ba4045808a42a404f401b80a200240ff875f0e7e006c0f881fb00ce119c02e803107be0d2c043848d091e170c349805b027a0d14295896d054622cc04284270125016e23381f103fe016c910820880bb002400d87490ebe07ec3ae8fdb0e661d547ec873703e233f4382862f1faa0bec2338067078207fc39f848f00b60f6c104862916e605841de8095081e4124061834b0109016e1e086f101d6058a02bc73f023204b200dc05100120f040ff875f0eaa1d7439f8307061a015c12a81f507b6082400d821700b6252c81b805d029e034402f405d832212bc018831080b709541c5820907b607d41e081ff00b6017202fc9e501b629ba02ec03108b6252c06890371fb2341c255405b8322252c81b8fd907da365408f81251de62dfc751401b80361e9c52b885f16ad006e00d8b8080af00241e08ab880a300241e0873f10da0f0417d82751bb60c1c1868a468037217c5ac40098012006c02881f5060e04b43d38a6e80a30c3c00d873f0de20144144837921761d24069405180120c3c1838ba50f4e2e8200dc01b00a20e3c02b804d8636058a00dc00900a20e3c144827d0796006c08a87390e6a1d7c3aa874905f60c3c026816304fa04e41b680eb0fb21f8441b884f120a3692026c73f075a2a043d383fb179208c4232853b0ac61284026887915b2215c1b6920901aa235a02bc0090e7e0c3c186822b0f4e2e12028c009025a00240fa830d00a2015c3d38a1280af07d439f812d0f4e335442f80e10289014652b87a714b5002617d80510006) (ReplayFast.packedGroup 6 0x88c3de8a6c802f002400d8aa8802b005400b91ca80370034004801300320dcc1464017801a00241ba828d003207b400b401980060014042812d142219c45214017801a14a436e83750526001404283fd0a7200040348011022213442b08707191232142eb83b501be27f200ac00d0012281c55481ed00d2293c39680108027000c0028085025a27d43328154801b000c09687af0796000c0048ac9001a2ad41c98339188e01a4537801106f60c0c48189f714261b447f8884900260e241cb82cb20221bf4156401380060f2c1c98c4700d200040888011020e0c0c002812d05a20c0438c80e50c1e327c05a832b04a2204a006c00d001200140428ac90002055c0348a6f0022044450984d1020e322408b400b87960dcc23381fb0226248403b859b0482271a004c0031221001600180090726001400582db0556090a005c003002e002c00a8069000a004c1bf80090726009c1c8816306360eba00bc003002a005c8f7858f0b32250200bc0030026005400b800b00120e4c034800506fe0b0200bc015000a004c16491ef002e131200ac005002a000c8488036802b0f2c001800b000a00241c9801500320f241c88026803300241c980050016056400ad0b900360062009c00b000a00241c98013175a005400e801985a2000c00c401d82b2006e001812f0c220c0400cc74b04ee007200ac00300262eb400a802f024e04ba00ac013175a006400a802e8033055c632401580060edc847899a8027000c005800500120e4c096806902aa09640098015002e00c40018009001600141c982d10581005e001812d0012002c034815504b200141c9812f0e760bbc43681cd02a10056001800907260014005812d00d2055412c8013002a04bc0ac4015800601a4002829b076e0562009c00300d6408c82d91e70592190413b8c69018d002e001800907260b0c00580150006004c00582c3000a0024096801702ae01a4008801900661ebc4fb8ab500f629ba00cc01700d2002c01783cb00d200440058157058600243088301003e07440e580c100321e8438c801a803f184432680730765004e1e580030026007c00581668027007c005801300120e4c02d829b008201cc2ee859f07fe027401c401f8026002c00b805b007d005e001800907260b0c1d7401380060b0c0048393075e004c38c82c30012055c03480650e06006c00840138006002c1618005001204b400b8013025e055c02d87af14de01741818f8e8037000c1c9812d0f5e0ab41c4888914dd005e001800b058600241c9801585a60eba009c00300160b0c004839300ea0eba006c003047d002e1e5834b000b000c004812d0f6a000c0048001072604b41d782c302aa096400283910099002600583c10796000c008800b001200340968157071e29fc1a5800307960bc4014831707923eca006c003001600240ab8a7f071e003400183cb034600a4021400980060f04008801309b20f6c12a81f5070e001c096831919aa005c00a81a300120d8c13e885f202a14d40228204802b000c1e5812d000e004426c801704aa1c6485181f501a20bc401480150f4e006c1348109142633646828385020a02ac29640178796000c1a582f10052006c7ce40098012223200ac3cb00060f8c0038029003608ca009c003000e33540aa8319078204b45088aa91512290c009806308e5003e00181b48017003c0058003079604b40fa8015021e0d2c0d180110f4e284c53782a91569005600180070062095400a8017212e31940ac4017800604b41788007006207d43d38337142629bc0818eee802b09542c680030996001c018812d04aa1c641ed81f5005e022c3d3801b142629bc55a89f70706040c00a400b8796001c1ed89f503ea2b245368a11010e2aa4005856506961aa40d18ab280170f2c00383db13ea095438c81f51592150c508838311162964851866f155215943db86a90ffa1fec55987c910f6002c008802500cd003e0078a7f055602da007c003001e004452e8a0105523c4453b8a492176015a007c10f001e000c0348a7f03f60032007c06914fe0cdc00b8391001d005e1e58003025a0bc443680291f3a015c1448326801f000c0968a7f05e229d451980bd00fa19cc72b83b71ca5003653b80a500ad002e00183670a2a129a002c003025a05545088a43187a2aa2001c003001a003c005800501061baa007c3cb001a003c00580f50022007c8338017107e47e412a83bf009e428c41380470e0e3b0c7098ebd1dc20b1413d821d18bd007e1e5800d001e004401591f904aa013c8518059052e011c0888707023a1ab40484017801600ac00b806c800b00ac0028067052e00ac00280670022013c01681110e0e00f476c4005801e00341ed8005156a27bc027808c801f07d4006c1630046007c028400b879609d40b1801f0056008c18591a5046a190c3278b7d011d0016049804b006a002c301860d0126003409d8021000a0ffc04c4005879600ac1ab863100090036006802b001d00d600684750056023c007c25b001d003623a802b001a023c0a5400d801a00860988084801b002c049802b20d20034210805f21260f2c10c860301a21834015822501f60082006c00b0c1a01cc3228b7c801700b404984750016077c015868900fe00f414a800d01023a6474b8dfb227615c41b48e9f1cf200d4730400d8796)) (q (ReplayFast.packedGroup 4 0x4b431a80090ce2145c86d8a3308ca022402487d914ed00561e5800d000e00240028085007624e4173843514ea28cc39381991401000600180070012000451980690022055c0028085025a280419883cc8003000c1e58005010a04b40038009150218d44f3800d00d20044000839104c20c040f28a750c22005404480170c4e084c1b58a49003629dc0f8833900ca039404b815880371e142a081350f220bca00bc2630019005600180690022001c0048a750ac2001404283fd07620d8409686350f0a150409a800121b62204430846308ca1fd453b814700ca03541aa400d800e002450d800d13ce000c0048005010a04b43328a74801b000c0348157000e0024002812d0352044400686690166400c294827705361d9410d400d8006055c03480050222002400381a9001a02140968a1b0c7200440008ecb1de209dc02e84d104c2033453b400d800601a40ab800700020024002812d04a21d2c1c8830114ea18440068133063603c40d48111016900360018005010a04b40048a1b0cca279a004c393001a002400a920d02c50056001800d001207b400a8a5106120d3c09680690022005c0f188131411005e0018009001a00540028085025a24e45508a3b0ce22822004c00300120054559800d072642ec52c8a11002e0dd414682931486) (q (ReplayFast.packedGroup 3 0x2e001800703ea02c2004c0070012000c00382550e320f6c00280011422296400c80130aca264c1b2826503d2276402a82d914d900261ed81f5001e27dc52d8a1300120a3c00883c114dd002626c8005010a27dc52d8a130a820c343e64007800600040048a7f00ae000c1e58009000a044c0528a77000e0044005846702c61e3c80188a708c1001e003800914ea00244f38a01000600240528a77217629240028085025a19947888a1b01e62972003c009014a29dc85d8a49063628041c78f1114b90006004800702ae01a452e8011001a005454080011402158c85a87f91002216c53a80030ac604dc00280850a7e) (ReplayFast.packedGroup 1 0x18001000a001c0fa812d0f4e2aaa000c0011552001600380010012001442f8018800b000c003800903ea0014042812d001619c4007885f1489)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33684 : (runProg 6 (evenMask 217) (s33684,get4 s33684 0) p33684).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6507 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h34 h35 h64 h72 h76 h79 h80 h84 h98 h103 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s33684 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3467,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1125,(R (R (R Z4773 u8 8) u72 72) u79 79),Z1125,Z1125⟩,⟨(R u109 Z1906 109),Z5935,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2659,Z7042,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z226 65),Z3733,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1287 93),(R (R Z4857 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2166,(R Z6258 u35 35),Z2166,Z2166⟩,⟨(R u127 Z2822 127),Z7231,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨(R u12 Z516 12),(R (R (R Z4020 u8 8) u72 72) u103 103),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1417,(R Z5265 u79 79),Z1417,Z1417⟩,⟨(R Z2291 u76 76),Z6638,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z2987,Z7490,Z2987,Z2987⟩⟩,⟨⟨Z908,Z4464,Z908,Z908⟩,⟨(R u29 Z1564 29),Z5596,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2482 u128 128),(R Z6851 u35 35),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3103 u128 128),Z7669,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3536,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1158,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1158,Z1158⟩,⟨(R Z1973 u98 98),Z6022,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u49 Z2682 49),Z7082,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3795,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1336,(R (R (R Z4876 u8 8) u72 72) u103 103),Z1336,Z1336⟩,⟨Z2212,Z6378,Z2212,Z2212⟩,⟨(R u64 Z2855 64),Z7273,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u12 Z574 12),Z4142,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1452,(R Z5300 u79 79),Z1452,Z1452⟩,⟨(R u109 Z2318 109),Z6732,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u127 Z3026 127),Z7510,(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩,⟨⟨(R u84 Z968 84),Z4546,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u80 Z1649 80),Z5659,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2515 113),Z6876,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7721,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1193,(R (R Z4822 u8 8) u72 72),Z1193,Z1193⟩,⟨Z2038,Z6102,Z2038,Z2038⟩,⟨Z2760,Z7115,Z2760,Z2760⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3860,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1360,(R (R Z4895 u8 8) u72 72),Z1360,Z1360⟩,⟨Z2237,(R Z6458 u35 35),Z2237,Z2237⟩,⟨(R Z2887 u128 128),Z7332,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4248 u79 79),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1489 93),Z5469,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2338 45),Z6768,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 Z3053 64),Z7542,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u84 Z1026 84),Z4668,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1814 u103 103),Z5723,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2549 113),Z6952,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3320,(R Z7785 u35 35),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3679,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R Z4840 u8 8) u72 72),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R Z2082 u72 72),Z6178,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2780,Z7180,Z2780,Z2780⟩⟩,⟨⟨Z478,(R (R Z3992 u8 8) u72 72),Z478,Z478⟩,⟨Z1395,Z5158,Z1395,Z1395⟩,⟨(R u12 Z2258 12),Z6526,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z2958,(R Z7367 u35 35),Z2958,Z2958⟩⟩,⟨⟨(R u80 Z819 80),Z4381,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1510 29),Z5542,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2393 45),(R Z6820 u35 35),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3072,Z7614,Z3072,Z3072⟩⟩,⟨⟨Z1042,(R (R Z4754 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1851,Z5775,Z1851,Z1851⟩,⟨(R u113 Z2604 113),Z6986,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3385,Z7825,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3493,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z1140,(R (R (R Z4777 u8 8) u72 72) u79 79),Z1140,Z1140⟩,⟨(R u34 Z1936 34),Z5966,(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R u84 Z2664 84),Z7051,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z247,Z3741,Z247,Z247⟩,⟨Z1304,(R (R Z4862 u8 8) u72 72),Z1304,Z1304⟩,⟨Z2178,Z6267,Z2178,Z2178⟩,⟨Z2840,Z7243,Z2840,Z2840⟩⟩,⟨⟨Z524,(R (R Z4028 u8 8) u72 72),Z524,Z524⟩,⟨(R u12 Z1425 12),(R Z5270 u79 79),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2297 45),Z6674,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2991,Z7495,Z2991,Z2991⟩⟩,⟨⟨(R u84 Z923 84),Z4490,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1581 93),Z5610,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2494 49),Z6857,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u64 Z3169 64),Z7678,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨Z35,Z3546,Z35,Z35⟩,⟨Z1169,(R (R Z4809 u8 8) u72 72),Z1169,Z1169⟩,⟨Z1987,Z6046,Z1987,Z1987⟩,⟨(R u113 Z2719 113),Z7087,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3813,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1346,(R (R (R Z4880 u8 8) u72 72) u103 103),Z1346,Z1346⟩,⟨Z2217,Z6394,Z2217,Z2217⟩,⟨Z2859,Z7281,Z2859,Z2859⟩⟩,⟨⟨(R u12 Z581 12),(R Z4196 u79 79),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1468 29),(R Z5310 u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2324 109),Z6743,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u127 Z3031 127),Z7516,(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨Z979,Z4572,Z979,Z979⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5676,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2519 113),Z6894,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u64 Z3276 64),(R Z7770 u35 35),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3614,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1197,(R (R Z4827 u8 8) u72 72),Z1197,Z1197⟩,⟨Z2051,Z6118,Z2051,Z2051⟩,⟨Z2768,Z7126,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z440 65),Z3873,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1370,(R (R Z4901 u8 8) u72 72),Z1370,Z1370⟩,⟨Z2241,Z6474,Z2241,Z2241⟩,⟨(R Z2892 u128 128),Z7337,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u80 Z708 80),Z4332,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1494 93),Z5479,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2358 109),Z6773,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3059 64),Z7547,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u84 Z1030 84),Z4696,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u34 Z1829 34),Z5739,(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R u113 Z2555 113),(R Z6962 u35 35),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3335,Z7799,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3691,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1232 84),(R (R Z4844 u8 8) u72 72),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u109 Z2115 109),(R Z6198 u35 35),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2784,Z7204,Z2784,Z2784⟩⟩,⟨⟨Z502,(R (R Z4000 u8 8) u72 72),Z502,Z502⟩,⟨Z1404,(R Z5225 u79 79),Z1404,Z1404⟩,⟨Z2263,(R Z6582 u35 35),Z2263,Z2263⟩,⟨Z2967,Z7372,Z2967,Z2967⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),Z4408,(R u80 (R (R Z827 u72 72) u79 79) 80),(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨(R u93 Z1530 93),Z5549,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6824,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨Z3082,Z7636,Z3082,Z3082⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4758 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1861,(R Z5794 u103 103),Z1861,Z1861⟩,⟨(R u113 Z2614 113),(R Z7003 u35 35),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3434,Z7846,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3500,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1145,(R (R (R Z4781 u8 8) u72 72) u79 79),Z1145,Z1145⟩,⟨Z1948,Z5986,Z1948,Z1948⟩,⟨(R u84 Z2669 84),Z7057,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z281,Z3760,Z281,Z281⟩,⟨Z1317,(R (R Z4866 u8 8) u72 72),Z1317,Z1317⟩,⟨Z2185,Z6282,Z2185,Z2185⟩,⟨(R u64 Z2845 64),(R Z7259 u35 35),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R (R Z4036 u8 8) u72 72),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R Z1435 u20 20),(R (R Z5277 u79 79) u103 103),(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R u45 Z2303 45),Z6713,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2995,Z7499,Z2995,Z2995⟩⟩,⟨⟨Z934,Z4500,Z934,Z934⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5625 u103 103),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2507 113),Z6863,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3206 u125 125) u128 128),(R Z7699 u35 35),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3566,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1173,(R (R Z4814 u8 8) u72 72),Z1173,Z1173⟩,⟨Z2001,(R Z6066 u35 35),Z2001,Z2001⟩,⟨Z2734,Z7092,Z2734,Z2734⟩⟩,⟨⟨(R Z321 u8 8),Z3830,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1351,(R (R Z4885 u8 8) u72 72),Z1351,Z1351⟩,⟨Z2224,Z6418,Z2224,Z2224⟩,⟨Z2870,Z7308,Z2870,Z2870⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4208 u79 79),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1474 29),Z5434,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2330 45),Z6753,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3035,(R Z7532 u35 35),Z3035,Z3035⟩⟩,⟨⟨(R u84 Z1018 84),Z4584,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5694,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u49 Z2524 49),Z6909,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u64 Z3280 64),(R Z7774 u35 35),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3632,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1201,(R (R Z4831 u8 8) u72 72),Z1201,Z1201⟩,⟨Z2067,Z6138,Z2067,Z2067⟩,⟨Z2772,Z7145,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z452 65),Z3878,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1383,Z5118,Z1383,Z1383⟩,⟨(R u12 Z2246 12),(R Z6498 u35 35),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u113 Z2927 113),Z7345,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z715,(R Z4340 u103 103),Z715,Z715⟩,⟨(R u29 Z1502 29),Z5503,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2362 109),(R Z6797 u35 35),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 Z3063 64),Z7558,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u84 Z1034 84),Z4710,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u34 Z1833 34),Z5747,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u49 Z2576 49),Z6974,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3352,Z7809,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z141,Z3710,Z141,Z141⟩,⟨(R u84 Z1240 84),(R (R Z4849 u8 8) u72 72),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u109 Z2128 109),Z6214,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2791,Z7209,Z2791,Z2791⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4008 u8 8) u72 72),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1408,(R Z5247 u79 79),Z1408,Z1408⟩,⟨Z2273,Z6602,Z2273,Z2273⟩,⟨Z2976,Z7378,Z2976,Z2976⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4430,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1534 93),(R Z5559 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u64 Z2452 64),(R Z6830 u35 35),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3092,(R Z7653 u35 35),Z3092,Z3092⟩⟩,⟨⟨Z1095,(R (R Z4762 u8 8) u72 72),Z1095,Z1095⟩,⟨(R Z1865 u98 98),Z5814,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2628,Z7013,Z2628,Z2628⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3506,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1149,(R (R Z4801 u8 8) u72 72),Z1149,Z1149⟩,⟨Z1965,Z6006,Z1965,Z1965⟩,⟨(R u84 Z2673 84),Z7062,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z291,Z3773,Z291,Z291⟩,⟨Z1328,(R (R Z4871 u8 8) u72 72),Z1328,Z1328⟩,⟨Z2189,Z6358,Z2189,Z2189⟩,⟨Z2850,Z7266,Z2850,Z2850⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4044 u8 8) u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u84 Z1444 84),(R Z5283 u79 79),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2313 109),Z6724,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2999,Z7505,Z2999,Z2999⟩⟩,⟨⟨(R Z959 u20 20),Z4538,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u80 Z1638 80),Z5653,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2511 113),Z6869,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u127 Z3254 127),Z7707,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3575,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1181,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1181,Z1181⟩,⟨Z2032,Z6082,Z2032,Z2032⟩,⟨Z2750,Z7104,Z2750,Z2750⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3852,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1356,(R (R Z4890 u8 8) u72 72),Z1356,Z1356⟩,⟨Z2232,Z6434,Z2232,Z2232⟩,⟨Z2878,Z7314,Z2878,Z2878⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4232 u79 79),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1484 93),Z5451,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2334 45),Z6758,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u127 Z3043 127),(R Z7537 u35 35),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R u84 Z1022 84),(R Z4640 u103 103),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1800,Z5705,Z1800,Z1800⟩,⟨(R u49 Z2529 49),Z6947,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u64 Z3284 64),(R Z7779 u35 35),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3641,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1216,(R (R Z4835 u8 8) u72 72),Z1216,Z1216⟩,⟨(R (R Z2078 u72 72) u103 103),Z6154,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2776,Z7160,Z2776,Z2776⟩⟩,⟨⟨Z465,(R (R Z3978 u8 8) u72 72),Z465,Z465⟩,⟨Z1390,Z5144,Z1390,Z1390⟩,⟨(R u12 Z2252 12),Z6510,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u113 Z2939 113),(R Z7362 u35 35),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z746 u16 16),Z4358,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1506 29),Z5530,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2382,Z6806,Z2382,Z2382⟩,⟨Z3068,(R Z7598 u35 35),Z3068,Z3068⟩⟩,⟨⟨(R u84 Z1038 84),Z4722,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1837,Z5757,Z1837,Z1837⟩,⟨(R u49 Z2588 49),Z6979,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3373,Z7820,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3718,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1254,(R (R Z4853 u8 8) u72 72),Z1254,Z1254⟩,⟨(R u34 Z2151 34),Z6238,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨(R u127 Z2815 127),Z7219,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4013 u8 8) u72 72),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1412,(R Z5254 u79 79),Z1412,Z1412⟩,⟨Z2280,Z6618,Z2280,Z2280⟩,⟨Z2983,Z7386,Z2983,Z2983⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4454,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1553,Z5581,Z1553,Z1553⟩,⟨Z2472,Z6837,Z2472,Z2472⟩,⟨(R Z3099 u128 128),Z7661,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z1114,(R (R (R Z4769 u8 8) u72 72) u79 79),Z1114,Z1114⟩,⟨(R Z1870 u98 98),Z5864,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R Z2651 u20 20),Z7028,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3488,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1131,(R (R (R Z4774 u8 8) u72 72) u79 79),Z1131,Z1131⟩,⟨(R u109 Z1917 109),Z5954,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u84 Z2661 84),Z7046,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u65 Z227 65),Z3735,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1292 93),(R (R Z4859 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2172,Z6262,Z2172,Z2172⟩,⟨(R u127 Z2828 127),Z7235,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4022 u8 8) u72 72),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u12 Z1419 12),(R Z5266 u79 79),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R Z2292 u76 76),Z6654,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z2988,(R Z7492 u35 35),Z2988,Z2988⟩⟩,⟨⟨(R u84 Z920 84),Z4472,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1565 29),Z5605,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2490 49),(R Z6853 u35 35),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3104 u128 128),Z7670,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3540,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1160,(R (R Z4806 u8 8) u72 72),Z1160,Z1160⟩,⟨Z1974,Z6030,Z1974,Z1974⟩,⟨(R u113 Z2708 113),Z7083,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3797,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1337,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1337,Z1337⟩,⟨(R Z2213 u35 35),Z6382,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z2856,Z7275,Z2856,Z2856⟩⟩,⟨⟨(R u12 Z575 12),Z4162,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u84 Z1454 84),(R Z5301 u79 79),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2319 109),Z6736,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3028,(R Z7513 u35 35),Z3028,Z3028⟩⟩,⟨⟨(R u84 Z969 84),Z4548,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1654 u128 128),Z5660,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2516 113),Z6879,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7724,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3594,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1194,(R (R Z4823 u8 8) u72 72),Z1194,Z1194⟩,⟨Z2041,Z6106,Z2041,Z2041⟩,⟨Z2762,Z7121,Z2762,Z2762⟩⟩,⟨⟨Z406,Z3861,Z406,Z406⟩,⟨Z1362,(R (R Z4896 u8 8) u72 72),Z1362,Z1362⟩,⟨Z2238,Z6462,Z2238,Z2238⟩,⟨(R Z2888 u128 128),(R Z7334 u35 35),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z694 u16 16),Z4314,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1490 93),Z5471,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2339 45),(R Z6770 u35 35),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3055,Z7543,Z3055,Z3055⟩⟩,⟨⟨(R u84 Z1027 84),Z4676,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1815,(R Z5728 u103 103),Z1815,Z1815⟩,⟨(R u113 Z2550 113),Z6953,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3325,(R Z7789 u35 35),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3682,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1228 84),(R (R (R Z4841 u8 8) u72 72) u103 103),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2083,Z6182,Z2083,Z2083⟩,⟨Z2781,Z7181,Z2781,Z2781⟩⟩,⟨⟨Z484,(R (R Z3994 u8 8) u72 72),Z484,Z484⟩,⟨Z1396,Z5187,Z1396,Z1396⟩,⟨(R u12 Z2260 12),(R Z6570 u35 35),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2959,(R Z7368 u35 35),Z2959,Z2959⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z4382,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1527 93),(R Z5543 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2395 45),Z6821,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3076,Z7625,Z3076,Z3076⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4755 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1852,Z5777,Z1852,Z1852⟩,⟨(R u113 Z2605 113),Z6987,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3417,Z7833,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3495,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1142,(R (R (R Z4778 u8 8) u72 72) u79 79),Z1142,Z1142⟩,⟨(R u34 Z1937 34),Z5974,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨Z2665,Z7054,Z2665,Z2665⟩⟩,⟨⟨Z267,Z3756,Z267,Z267⟩,⟨Z1307,(R (R Z4863 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2181,Z6270,Z2181,Z2181⟩,⟨Z2841,Z7245,Z2841,Z2841⟩⟩,⟨⟨Z531,(R (R Z4030 u8 8) u72 72),Z531,Z531⟩,⟨Z1426,(R Z5271 u79 79),Z1426,Z1426⟩,⟨(R u45 Z2298 45),Z6682,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2992,Z7496,Z2992,Z2992⟩⟩,⟨⟨(R u84 Z924 84),Z4492,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5618,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2503 49),Z6858,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3183,Z7680,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3547,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1170,(R (R Z4810 u8 8) u72 72),Z1170,Z1170⟩,⟨(R Z1998 u35 35),Z6050,(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨(R u113 Z2720 113),Z7088,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z300,Z3818,Z300,Z300⟩,⟨Z1347,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1347,Z1347⟩,⟨Z2218,Z6402,Z2218,Z2218⟩,⟨(R u64 Z2860 64),Z7284,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u12 Z585 12),(R Z4202 u79 79),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1469 29),Z5419,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2326 109),Z6746,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u127 Z3032 127),Z7519,(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨Z988,Z4574,Z988,Z988⟩,⟨(R u34 Z1723 34),Z5678,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u113 Z2521 113),Z6896,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u64 Z3277 64),(R Z7771 u35 35),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3615,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1198,(R (R Z4828 u8 8) u72 72),Z1198,Z1198⟩,⟨(R Z2053 u8 8),Z6122,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2769,(R Z7137 u35 35),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z441 65),Z3874,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1374,(R (R Z5065 u79 79) u103 103),Z1374,Z1374⟩,⟨Z2242,Z6478,Z2242,Z2242⟩,⟨Z2893,Z7338,Z2893,Z2893⟩⟩,⟨⟨(R u80 Z710 80),Z4334,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1496 93),Z5490,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2359 109),Z6774,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3060,Z7553,Z3060,Z3060⟩⟩,⟨⟨(R u84 Z1031 84),Z4698,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u34 Z1830 34),Z5743,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u113 Z2557 113),Z6966,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3337,Z7800,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3694,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1234 84),(R (R Z4845 u8 8) u72 72),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u109 Z2116 109),Z6202,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2785,(R Z7206 u35 35),Z2785,Z2785⟩⟩,⟨⟨Z504,(R (R Z4002 u8 8) u72 72),Z504,Z504⟩,⟨Z1405,(R (R Z5227 u79 79) u103 103),Z1405,Z1405⟩,⟨Z2269,(R Z6586 u35 35),Z2269,Z2269⟩,⟨Z2970,Z7374,Z2970,Z2970⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z4412,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1531 93),Z5555,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6825,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,⟨Z3086,Z7637,Z3086,Z3086⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4759 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1862,Z5798,Z1862,Z1862⟩,⟨(R u113 Z2615 113),(R Z7004 u35 35),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3501,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1146,(R (R (R Z4782 u8 8) u72 72) u79 79),Z1146,Z1146⟩,⟨Z1953,(R Z5994 u35 35),Z1953,Z1953⟩,⟨(R u84 Z2670 84),(R Z7059 u35 35),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z282,Z3762,Z282,Z282⟩,⟨Z1321,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1321,Z1321⟩,⟨(R Z2186 u98 98),Z6286,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2846,(R Z7262 u35 35),Z2846,Z2846⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4038 u8 8) u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1440,(R Z5279 u79 79),Z1440,Z1440⟩,⟨(R u45 Z2304 45),Z6718,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2996,Z7501,Z2996,Z2996⟩⟩,⟨⟨Z936,Z4506,Z936,Z936⟩,⟨Z1606,Z5647,Z1606,Z1606⟩,⟨(R u113 Z2508 113),Z6864,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R Z3207 u125 125) u128 128),(R Z7702 u35 35),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3569,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1175,(R (R Z4815 u8 8) u72 72),Z1175,Z1175⟩,⟨(R Z2002 u35 35),Z6070,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨Z2742,Z7093,Z2742,Z2742⟩⟩,⟨⟨(R Z323 u8 8),Z3843,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1353,(R (R Z4886 u8 8) u72 72),Z1353,Z1353⟩,⟨Z2225,Z6422,Z2225,Z2225⟩,⟨Z2872,Z7309,Z2872,Z2872⟩⟩,⟨⟨Z618,(R Z4216 u79 79),Z618,Z618⟩,⟨(R u29 Z1477 29),Z5436,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2331 45),(R Z6755 u35 35),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u127 Z3037 127),(R Z7533 u35 35),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R u84 Z1019 84),Z4608,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u34 (R Z1735 u33 33) 34),Z5695,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u49 (R u34 Z2525 34) 49),Z6912,(R u49 (R u34 Z2525 34) 49),(R u49 (R u34 Z2525 34) 49)⟩,⟨(R u64 Z3281 64),(R Z7776 u35 35),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3633,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1203,(R (R Z4832 u8 8) u72 72),Z1203,Z1203⟩,⟨Z2068,Z6142,Z2068,Z2068⟩,⟨Z2773,Z7152,Z2773,Z2773⟩⟩,⟨⟨Z455,Z3879,Z455,Z455⟩,⟨Z1384,(R Z5119 u103 103),Z1384,Z1384⟩,⟨(R u12 Z2249 12),Z6502,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u113 Z2928 113),Z7346,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z722,Z4350,Z722,Z722⟩,⟨(R u29 Z1503 29),Z5521,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2363 109),Z6798,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3064 64),Z7559,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u84 Z1035 84),Z4712,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u34 Z1834 34),Z5748,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u49 Z2577 49),Z6975,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3353,Z7810,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3713,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1242,(R (R Z4850 u8 8) u72 72),Z1242,Z1242⟩,⟨Z2133,Z6218,Z2133,Z2133⟩,⟨Z2797,Z7210,Z2797,Z2797⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4009 u8 8) u72 72),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1409,(R Z5249 u79 79),Z1409,Z1409⟩,⟨Z2274,Z6606,Z2274,Z2274⟩,⟨Z2978,Z7380,Z2978,Z2978⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4432,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1535 93),(R Z5560 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2457 u16 16),Z6831,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3093,(R Z7654 u35 35),Z3093,Z3093⟩⟩,⟨⟨Z1107,(R (R Z4764 u8 8) u72 72),Z1107,Z1107⟩,⟨(R Z1866 u98 98),(R Z5821 u103 103),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2645,Z7016,Z2645,Z2645⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3527,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1151,(R (R Z4802 u8 8) u72 72),Z1151,Z1151⟩,⟨Z1966,Z6010,Z1966,Z1966⟩,⟨(R u84 Z2674 84),Z7063,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z292,Z3774,Z292,Z292⟩,⟨Z1330,(R (R Z4872 u8 8) u72 72),Z1330,Z1330⟩,⟨Z2192,(R Z6366 u35 35),Z2192,Z2192⟩,⟨(R u64 Z2851 64),Z7267,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u12 Z568 12),Z4130,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1446,(R (R Z5286 u79 79) u103 103),Z1446,Z1446⟩,⟨(R u109 Z2314 109),Z6725,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3009,Z7506,Z3009,Z3009⟩⟩,⟨⟨(R Z960 u20 20),Z4540,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u80 Z1640 80),Z5654,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2512 113),Z6872,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u127 Z3255 127),Z7709,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3578,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1184,(R (R Z4819 u8 8) u72 72),Z1184,Z1184⟩,⟨Z2033,Z6086,Z2033,Z2033⟩,⟨Z2754,Z7105,Z2754,Z2754⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3854,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1357,(R (R Z4891 u8 8) u72 72),Z1357,Z1357⟩,⟨Z2233,Z6438,Z2233,Z2233⟩,⟨Z2879,Z7318,Z2879,Z2879⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4236 u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1485 93),Z5461,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2335 45),Z6759,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u127 Z3044 127),Z7539,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R u84 Z1023 84),(R Z4644 u103 103),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1811,(R Z5717 u103 103),Z1811,Z1811⟩,⟨(R u49 (R u34 Z2530 34) 49),Z6948,(R u49 (R u34 Z2530 34) 49),(R u49 (R u34 Z2530 34) 49)⟩,⟨(R u64 (R Z3289 u63 63) 64),(R Z7780 u35 35),(R u64 (R Z3289 u63 63) 64),(R u64 (R Z3289 u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3672,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z4836 u8 8) u72 72),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R (R Z2079 u72 72) u103 103),Z6158,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2777,Z7165,Z2777,Z2777⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z3980 u8 8) u72 72),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1392,Z5145,Z1392,Z1392⟩,⟨Z2254,Z6514,Z2254,Z2254⟩,⟨(R Z2942 u125 125),(R Z7363 u35 35),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z747 u16 16),Z4360,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1507 29),Z5538,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2383 45),Z6813,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 Z3069 64),(R Z7599 u35 35),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u84 Z1039 84),Z4724,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1838,(R Z5764 u103 103),Z1838,Z1838⟩,⟨(R u49 Z2590 49),(R Z6983 u35 35),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3375,Z7821,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z194,Z3719,Z194,Z194⟩,⟨(R u29 Z1255 29),(R (R Z4854 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u34 Z2156 34),Z6242,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2817,Z7224,Z2817,Z2817⟩⟩,⟨⟨Z512,(R (R Z4014 u8 8) u72 72),Z512,Z512⟩,⟨Z1413,(R Z5255 u79 79),Z1413,Z1413⟩,⟨Z2282,Z6622,Z2282,Z2282⟩,⟨Z2984,Z7389,Z2984,Z2984⟩⟩,⟨⟨Z883,Z4456,Z883,Z883⟩,⟨(R u29 Z1554 29),Z5584,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u80 Z2474 80),(R Z6848 u35 35),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R Z3100 u128 128),Z7662,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z1117,(R (R (R Z4770 u8 8) u72 72) u79 79),Z1117,Z1117⟩,⟨Z1871,Z5866,Z1871,Z1871⟩,⟨(R Z2652 u20 20),Z7029,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1137,(R (R (R Z4775 u8 8) u72 72) u79 79),Z1137,Z1137⟩,⟨(R Z1920 u103 103),Z5958,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2662,Z7047,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z239 65),Z3737,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1293 93),(R (R (R Z4860 u8 8) u72 72) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2174,Z6265,Z2174,Z2174⟩,⟨(R u127 Z2831 127),Z7240,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4024 u8 8) u72 72),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1420,(R Z5268 u79 79),Z1420,Z1420⟩,⟨(R Z2293 u76 76),Z6658,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2989,Z7493,Z2989,Z2989⟩⟩,⟨⟨(R u84 Z921 84),Z4474,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1567 29),Z5606,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2491 49),(R Z6854 u35 35),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7673,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3542,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1165,(R (R Z4807 u8 8) u72 72),Z1165,Z1165⟩,⟨(R Z1975 u98 98),Z6034,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u113 Z2713 113),Z7084,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3799,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1343,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1343,Z1343⟩,⟨(R Z2214 u35 35),Z6386,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R u64 Z2857 64),Z7278,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u12 Z579 12),Z4174,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u84 Z1457 84),(R Z5307 u79 79),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 Z2321 109),(R Z6739 u35 35),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3029,Z7514,Z3029,Z3029⟩⟩,⟨⟨(R u84 Z970 84),Z4556,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5661,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2517 113),Z6887,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7725,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3595,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1195,(R (R Z4824 u8 8) u72 72),Z1195,Z1195⟩,⟨Z2042,Z6107,Z2042,Z2042⟩,⟨Z2763,Z7122,Z2763,Z2763⟩⟩,⟨⟨(R u1 Z408 1),Z3866,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1368,(R (R Z4898 u8 8) u72 72),Z1368,Z1368⟩,⟨Z2239,Z6466,Z2239,Z2239⟩,⟨(R Z2890 u128 128),Z7335,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z695 u16 16),Z4316,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1491 93),Z5474,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2356 109),Z6771,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 Z3057 64),Z7544,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u84 Z1028 84),Z4680,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1817 u103 103),(R Z5729 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2552 113),Z6956,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3328,Z7797,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3684,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1229,(R (R Z4842 u8 8) u72 72),Z1229,Z1229⟩,⟨(R u45 Z2084 45),Z6186,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2782,Z7202,Z2782,Z2782⟩⟩,⟨⟨Z491,(R (R Z3996 u8 8) u72 72),Z491,Z491⟩,⟨Z1401,(R Z5212 u79 79),Z1401,Z1401⟩,⟨(R u12 Z2261 12),(R Z6574 u35 35),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z2962,Z7370,Z2962,Z2962⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),Z4386,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1528 93),Z5545,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2397 45),Z6822,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3080,(R Z7634 u35 35),Z3080,Z3080⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4756 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1853,Z5784,Z1853,Z1853⟩,⟨(R u113 Z2612 113),(R Z7001 u35 35),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3432,Z7835,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3496,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1143,(R (R (R Z4779 u8 8) u72 72) u79 79),Z1143,Z1143⟩,⟨Z1940,Z5978,Z1940,Z1940⟩,⟨(R u84 Z2667 84),Z7055,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R Z269 u8 8),Z3758,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1310,(R (R Z4864 u8 8) u72 72),Z1310,Z1310⟩,⟨(R Z2183 u98 98),Z6274,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u64 Z2842 64),(R Z7257 u35 35),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z4032 u8 8) u72 72),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u12 Z1429 12),(R Z5273 u79 79),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u45 Z2299 45),Z6690,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2993,Z7497,Z2993,Z2993⟩⟩,⟨⟨Z926,Z4496,Z926,Z926⟩,⟨(R u93 Z1590 93),Z5621,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6860,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,⟨Z3202,(R Z7697 u35 35),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3563,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1171,(R (R Z4811 u8 8) u72 72),Z1171,Z1171⟩,⟨(R Z1999 u35 35),Z6054,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨(R u113 Z2726 113),Z7089,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z315,Z3821,Z315,Z315⟩,⟨Z1348,(R (R Z4883 u8 8) u72 72),Z1348,Z1348⟩,⟨Z2220,Z6406,Z2220,Z2220⟩,⟨Z2867,Z7285,Z2867,Z2867⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4204 u79 79),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1470 29),Z5424,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6748,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3033,Z7520,Z3033,Z3033⟩⟩,⟨⟨(R u84 Z1016 84),Z4576,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u34 Z1726 34),(R Z5681 u103 103),(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨Z2522,Z6903,Z2522,Z2522⟩,⟨(R u64 Z3278 64),(R Z7772 u35 35),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨Z88,Z3616,Z88,Z88⟩,⟨Z1199,(R (R Z4829 u8 8) u72 72),Z1199,Z1199⟩,⟨(R Z2055 u8 8),Z6126,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2770,(R Z7138 u35 35),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z446 65),Z3875,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1380,Z5093,Z1380,Z1380⟩,⟨Z2243,Z6482,Z2243,Z2243⟩,⟨(R u49 Z2895 49),Z7339,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z711 80),Z4336,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5491,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2360 109),Z6777,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3061,Z7554,Z3061,Z3061⟩⟩,⟨⟨(R u84 Z1032 84),Z4700,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u34 Z1831 34),Z5744,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R Z2574 u98 98),Z6971,(R Z2574 u98 98),(R Z2574 u98 98)⟩,⟨Z3341,Z7801,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3707,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1236,(R (R Z4846 u8 8) u72 72),Z1236,Z1236⟩,⟨(R u109 Z2121 109),Z6206,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2786,Z7207,Z2786,Z2786⟩⟩,⟨⟨Z505,(R (R Z4004 u8 8) u72 72),Z505,Z505⟩,⟨Z1406,(R Z5233 u79 79),Z1406,Z1406⟩,⟨Z2270,(R Z6590 u35 35),Z2270,Z2270⟩,⟨Z2973,Z7375,Z2973,Z2973⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4416,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1532 93),Z5556,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2435,Z6826,Z2435,Z2435⟩,⟨Z3087,Z7638,Z3087,Z3087⟩⟩,⟨⟨(R u93 Z1083 93),(R (R (R Z4760 u8 8) u72 72) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1863,Z5811,Z1863,Z1863⟩,⟨(R u113 Z2616 113),Z7009,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3503,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1147,(R (R Z4799 u8 8) u72 72),Z1147,Z1147⟩,⟨Z1954,Z5998,Z1954,Z1954⟩,⟨Z2671,Z7060,Z2671,Z2671⟩⟩,⟨⟨Z283,Z3763,Z283,Z283⟩,⟨Z1322,(R (R Z4869 u8 8) u72 72),Z1322,Z1322⟩,⟨(R Z2187 u98 98),Z6350,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2847,(R Z7263 u35 35),Z2847,Z2847⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R (R Z4040 u8 8) u72 72),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u84 Z1441 84),(R Z5281 u79 79),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2306 45),Z6719,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2997,(R Z7503 u35 35),Z2997,Z2997⟩⟩,⟨⟨(R Z957 u20 20),Z4508,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u64 Z1624 64),Z5648,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2509 113),Z6866,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R Z3208 u125 125) u128 128),(R Z7703 u35 35),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3572,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1178,(R (R Z4816 u8 8) u72 72),Z1178,Z1178⟩,⟨Z2030,Z6074,Z2030,Z2030⟩,⟨Z2748,Z7096,Z2748,Z2748⟩⟩,⟨⟨(R Z325 u8 8),Z3847,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1354,(R (R Z4887 u8 8) u72 72),Z1354,Z1354⟩,⟨Z2229,Z6426,Z2229,Z2229⟩,⟨Z2873,(R Z7311 u35 35),Z2873,Z2873⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4224 u79 79) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1479 29),Z5439,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2332 45),Z6756,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u127 Z3038 127),(R Z7535 u35 35),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R u84 Z1020 84),Z4612,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5702,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u49 Z2526 49),Z6929,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u64 Z3282 64),(R Z7777 u35 35),(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3635,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1205,(R (R Z4833 u8 8) u72 72),Z1205,Z1205⟩,⟨Z2070,Z6146,Z2070,Z2070⟩,⟨Z2774,Z7153,Z2774,Z2774⟩⟩,⟨⟨Z459,Z3881,Z459,Z459⟩,⟨Z1385,(R Z5130 u103 103),Z1385,Z1385⟩,⟨Z2250,Z6506,Z2250,Z2250⟩,⟨(R u113 Z2933 113),Z7348,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z741,Z4354,Z741,Z741⟩,⟨(R u29 Z1504 29),(R Z5524 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2364 109),Z6801,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u64 Z3065 64),Z7571,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u84 Z1036 84),Z4714,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1835,Z5750,Z1835,Z1835⟩,⟨(R u49 Z2579 49),Z6976,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3357,Z7818,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3715,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1245 84),(R (R (R Z4851 u8 8) u72 72) u103 103),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2136,Z6222,Z2136,Z2136⟩,⟨(R Z2809 u63 63),Z7212,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4010 u8 8) u72 72),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1410,(R (R Z5250 u79 79) u103 103),Z1410,Z1410⟩,⟨Z2276,Z6610,Z2276,Z2276⟩,⟨Z2979,Z7383,Z2979,Z2979⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4436,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1536 93),Z5569,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u80 Z2468 80),Z6832,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3094,(R Z7655 u35 35),Z3094,Z3094⟩⟩,⟨⟨Z1108,(R (R Z4765 u8 8) u72 72),Z1108,Z1108⟩,⟨(R Z1867 u98 98),Z5847,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2649,Z7017,Z2649,Z2649⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3528,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1154,(R (R Z4803 u8 8) u72 72),Z1154,Z1154⟩,⟨(R Z1971 u98 98),Z6014,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2675,Z7065,Z2675,Z2675⟩⟩,⟨⟨Z293,Z3793,Z293,Z293⟩,⟨Z1333,(R (R Z4873 u8 8) u72 72),Z1333,Z1333⟩,⟨Z2199,Z6370,Z2199,Z2199⟩,⟨Z2852,Z7269,Z2852,Z2852⟩⟩,⟨⟨(R u12 Z569 12),Z4134,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u84 Z1448 84),(R Z5298 u79 79),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u109 Z2315 109),Z6726,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3020 u63 63),Z7508,(R Z3020 u63 63),(R Z3020 u63 63)⟩⟩,⟨⟨Z962,Z4542,Z962,Z962⟩,⟨(R u80 Z1644 80),Z5656,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2513 113),Z6874,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7712,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3585,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1186,(R (R Z4820 u8 8) u72 72),Z1186,Z1186⟩,⟨Z2035,Z6090,Z2035,Z2035⟩,⟨Z2756,Z7107,Z2756,Z2756⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3855,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1358,(R (R Z4892 u8 8) u72 72),Z1358,Z1358⟩,⟨Z2235,Z6442,Z2235,Z2235⟩,⟨Z2882,(R Z7323 u35 35),Z2882,Z2882⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4240 u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1486 93),Z5466,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2336 45),Z6762,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3049,Z7540,Z3049,Z3049⟩⟩,⟨⟨(R u84 Z1024 84),Z4662,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1812 u103 103),Z5721,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2531 49),(R Z6950 u35 35),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3317,(R Z7782 u35 35),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3674,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z4838 u8 8) u72 72),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6162,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2778,Z7176,Z2778,Z2778⟩⟩,⟨⟨(R u12 Z472 12),(R (R (R Z3982 u8 8) u72 72) u79 79),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1393,Z5148,Z1393,Z1393⟩,⟨(R u12 Z2255 12),Z6518,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2946,(R Z7364 u35 35),Z2946,Z2946⟩⟩,⟨⟨(R Z748 u16 16),Z4362,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1508 29),Z5539,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2384 45),Z6816,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u64 Z3070 64),Z7605,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u84 Z1040 84),(R (R (R Z4751 u8 8) u72 72) u79 79),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1849,(R Z5766 u103 103),Z1849,Z1849⟩,⟨(R u113 Z2602 113),Z6984,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3382,Z7823,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3724,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1281 93),(R (R Z4855 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2159,Z6246,Z2159,Z2159⟩,⟨(R u127 Z2818 127),Z7227,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4016 u8 8) u72 72),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1414,(R Z5256 u79 79),Z1414,Z1414⟩,⟨Z2285,Z6630,Z2285,Z2285⟩,⟨Z2985,Z7390,Z2985,Z2985⟩⟩,⟨⟨(R Z906 u20 20),Z4458,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1555 29),Z5587,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u80 Z2476 80),(R Z6849 u35 35),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3101 u128 128),Z7667,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z1119,(R (R (R Z4771 u8 8) u72 72) u79 79),Z1119,Z1119⟩,⟨(R u45 Z1873 45),Z5869,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2653 u20 20),Z7037,(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3491,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1138,(R (R (R (R Z4776 u8 8) u72 72) u79 79) u103 103),Z1138,Z1138⟩,⟨Z1924,Z5962,Z1924,Z1924⟩,⟨(R u84 Z2663 84),Z7050,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z244,Z3738,Z244,Z244⟩,⟨(R u93 Z1299 93),(R (R Z4861 u8 8) u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2175,Z6266,Z2175,Z2175⟩,⟨(R Z2836 u103 103),Z7241,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4026 u8 8) u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u12 Z1423 12),(R (R Z5269 u79 79) u103 103),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R Z2294 u76 76),Z6662,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2990,Z7494,Z2990,Z2990⟩⟩,⟨⟨(R u84 Z922 84),Z4476,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1580 93),Z5608,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2492 49),Z6856,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3158,Z7674,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3545,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1167,(R (R Z4808 u8 8) u72 72),Z1167,Z1167⟩,⟨(R Z1976 u98 98),Z6038,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u113 Z2714 113),(R Z7086 u35 35),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z298,Z3800,Z298,Z298⟩,⟨Z1345,(R (R (R Z4879 u8 8) u72 72) u103 103),Z1345,Z1345⟩,⟨(R Z2215 u35 35),Z6390,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨(R u64 Z2858 64),Z7280,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u12 Z580 12),(R Z4194 u79 79),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R Z1462 u76 76),(R Z5308 u79 79),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2322 109),Z6742,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u127 Z3030 127),Z7515,(R u127 Z3030 127),(R u127 Z3030 127)⟩⟩,⟨⟨(R u84 Z971 84),(R Z4558 u103 103),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5674,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2518 113),(R Z6892 u35 35),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u64 Z3275 64),(R Z7769 u35 35),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1196,(R (R Z4826 u8 8) u72 72),Z1196,Z1196⟩,⟨Z2044,Z6114,Z2044,Z2044⟩,⟨Z2764,Z7125,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z434 65),Z3868,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1369,(R (R Z4899 u8 8) u72 72),Z1369,Z1369⟩,⟨Z2240,Z6470,Z2240,Z2240⟩,⟨(R Z2891 u128 128),Z7336,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z696,Z4318,Z696,Z696⟩,⟨(R u93 Z1493 93),Z5478,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2357 109),Z6772,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 Z3058 64),Z7546,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R u84 Z1029 84),Z4694,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1818,Z5734,Z1818,Z1818⟩,⟨(R u113 Z2553 113),Z6959,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3333,Z7798,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3689,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1231,(R (R Z4843 u8 8) u72 72),Z1231,Z1231⟩,⟨(R u109 Z2110 109),Z6190,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2783,Z7203,Z2783,Z2783⟩⟩,⟨⟨Z495,(R (R Z3998 u8 8) u72 72),Z495,Z495⟩,⟨Z1402,(R Z5223 u79 79),Z1402,Z1402⟩,⟨(R u12 Z2262 12),(R Z6578 u35 35),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z2965,Z7371,Z2965,Z2965⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z4388,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u93 Z1529 93),Z5547,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2409 109),Z6823,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3081,Z7635,Z3081,Z3081⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4757 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1854,Z5786,Z1854,Z1854⟩,⟨(R u113 Z2613 113),(R Z7002 u35 35),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3433,Z7844,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3498,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1144,(R (R (R Z4780 u8 8) u72 72) u79 79),Z1144,Z1144⟩,⟨(R u34 Z1943 34),Z5982,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨Z2668,Z7056,Z2668,Z2668⟩⟩,⟨⟨(R Z270 u8 8),Z3759,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1316,(R (R Z4865 u8 8) u72 72),Z1316,Z1316⟩,⟨(R Z2184 u98 98),Z6278,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2844,(R Z7258 u35 35),Z2844,Z2844⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R Z4034 u8 8) u72 72),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u12 Z1432 12),(R Z5275 u79 79),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u45 Z2302 45),Z6694,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2994,Z7498,Z2994,Z2994⟩⟩,⟨⟨Z927,Z4498,Z927,Z927⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5623,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2506 113),Z6861,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3205 u125 125) u128 128),(R Z7698 u35 35),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3564,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1172,(R (R Z4813 u8 8) u72 72),Z1172,Z1172⟩,⟨(R Z2000 u35 35),Z6058,(R Z2000 u35 35),(R Z2000 u35 35)⟩,⟨(R Z2731 u125 125),Z7091,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z320,Z3823,Z320,Z320⟩,⟨Z1349,(R (R Z4884 u8 8) u72 72),Z1349,Z1349⟩,⟨Z2223,(R Z6414 u35 35),Z2223,Z2223⟩,⟨Z2869,Z7307,Z2869,Z2869⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4206 u79 79),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1473 29),Z5433,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2329,Z6752,Z2329,Z2329⟩,⟨Z3034,(R Z7531 u35 35),Z3034,Z3034⟩⟩,⟨⟨(R u84 Z1017 84),Z4580,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u34 (R Z1733 u33 33) 34),Z5693,(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R u49 Z2523 49),(R Z6908 u35 35),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u64 Z3279 64),(R Z7773 u35 35),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3620,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1200,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1200,Z1200⟩,⟨(R Z2056 u8 8),(R Z6134 u35 35),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2771,(R Z7139 u35 35),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z447 65),Z3876,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1381,Z5117,Z1381,Z1381⟩,⟨Z2245,Z6486,Z2245,Z2245⟩,⟨(R u113 Z2921 113),(R Z7344 u35 35),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4338 u103 103),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1501 29),Z5492,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2361 109),Z6794,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3062,Z7555,Z3062,Z3062⟩⟩,⟨⟨(R u84 Z1033 84),Z4702,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u34 Z1832 34),Z5745,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨Z2575,(R Z6973 u35 35),Z2575,Z2575⟩,⟨Z3351,Z7803,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z139,Z3708,Z139,Z139⟩,⟨(R u84 Z1238 84),(R (R Z4847 u8 8) u72 72),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u109 Z2122 109),Z6210,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2787,Z7208,Z2787,Z2787⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4006 u8 8) u72 72),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1407,(R Z5237 u79 79),Z1407,Z1407⟩,⟨Z2271,(R Z6594 u35 35),Z2271,Z2271⟩,⟨Z2975,Z7377,Z2975,Z2975⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4422,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1533 93),Z5557,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u64 Z2449 64),Z6827,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3088,(R Z7652 u35 35),Z3088,Z3088⟩⟩,⟨⟨Z1091,(R (R Z4761 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1864,Z5812,Z1864,Z1864⟩,⟨(R u113 Z2617 113),Z7011,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1148,(R (R Z4800 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1960,Z6002,Z1960,Z1960⟩,⟨(R u84 Z2672 84),Z7061,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z290,Z3767,Z290,Z290⟩,⟨Z1327,(R (R Z4870 u8 8) u72 72),Z1327,Z1327⟩,⟨(R Z2188 u98 98),Z6354,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u64 Z2849 64),Z7265,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z4042 u8 8) u72 72),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1443,(R Z5282 u79 79),Z1443,Z1443⟩,⟨(R u45 Z2312 45),(R Z6722 u35 35),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2998,Z7504,Z2998,Z2998⟩⟩,⟨⟨(R Z958 u20 20),Z4534,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1627 u16 16),Z5650,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2510 113),Z6867,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3209 u125 125),Z7706,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3574,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1180,(R (R Z4817 u8 8) u72 72),Z1180,Z1180⟩,⟨Z2031,Z6078,Z2031,Z2031⟩,⟨Z2749,Z7100,Z2749,Z2749⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3850,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1355,(R (R Z4889 u8 8) u72 72),Z1355,Z1355⟩,⟨Z2230,Z6430,Z2230,Z2230⟩,⟨Z2876,Z7312,Z2876,Z2876⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4228 u79 79),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1483 29),Z5441,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2333 45),Z6757,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u127 Z3042 127),(R Z7536 u35 35),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R u84 Z1021 84),Z4616,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u34 (R Z1737 u33 33) 34),Z5703,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u49 (R u34 Z2528 34) 49),Z6946,(R u49 (R u34 Z2528 34) 49),(R u49 (R u34 Z2528 34) 49)⟩,⟨(R u64 Z3283 64),(R Z7778 u35 35),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3639,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1210,(R (R Z4834 u8 8) u72 72),Z1210,Z1210⟩,⟨Z2073,Z6150,Z2073,Z2073⟩,⟨Z2775,Z7154,Z2775,Z2775⟩⟩,⟨⟨(R u12 Z460 12),Z3890,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1386,Z5135,Z1386,Z1386⟩,⟨(R u12 Z2251 12),Z6507,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u113 Z2934 113),Z7350,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z745 u16 16),Z4356,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1505 29),Z5528,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2365 109),Z6804,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3066,(R Z7597 u35 35),Z3066,Z3066⟩⟩,⟨⟨(R u84 Z1037 84),Z4716,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1836,Z5754,Z1836,Z1836⟩,⟨(R u49 Z2586 49),Z6977,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3359,Z7819,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3716,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1251 u72 72),(R (R Z4852 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u34 Z2150 34),Z6226,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z2810,Z7213,Z2810,Z2810⟩⟩,⟨⟨Z510,(R (R Z4012 u8 8) u72 72),Z510,Z510⟩,⟨Z1411,(R Z5253 u79 79),Z1411,Z1411⟩,⟨Z2279,Z6614,Z2279,Z2279⟩,⟨Z2982,Z7384,Z2982,Z2982⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4442,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1552,Z5578,Z1552,Z1552⟩,⟨(R u80 Z2470 80),Z6833,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3098,Z7660,Z3098,Z3098⟩⟩,⟨⟨Z1111,(R (R Z4766 u8 8) u72 72),Z1111,Z1111⟩,⟨(R Z1868 u98 98),Z5863,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R Z2650 u20 20),Z7025,(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3531,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1155,(R (R Z4804 u8 8) u72 72),Z1155,Z1155⟩,⟨(R Z1972 u98 98),Z6018,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2681,Z7066,Z2681,Z2681⟩⟩,⟨⟨(R Z294 u72 72),Z3794,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1335,(R (R Z4874 u8 8) u72 72),Z1335,Z1335⟩,⟨(R Z2211 u35 35),Z6374,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z2853,Z7270,Z2853,Z2853⟩⟩,⟨⟨(R u12 Z573 12),Z4138,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u84 Z1450 84),(R Z5299 u79 79),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2317 109),Z6729,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3023,Z7509,Z3023,Z3023⟩⟩,⟨⟨(R u84 Z967 84),Z4544,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u80 Z1646 80),Z5657,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2514 113),Z6875,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7718,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1187,(R (R Z4821 u8 8) u72 72),Z1187,Z1187⟩,⟨Z2036,Z6094,Z2036,Z2036⟩,⟨Z2758,Z7111,Z2758,Z2758⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3857,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1359,(R (R Z4894 u8 8) u72 72),Z1359,Z1359⟩,⟨Z2236,Z6450,Z2236,Z2236⟩,⟨Z2885,Z7324,Z2885,Z2885⟩⟩,⟨⟨Z671,(R Z4244 u79 79),Z671,Z671⟩,⟨(R u93 Z1487 93),Z5467,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2337 45),Z6767,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3052,Z7541,Z3052,Z3052⟩⟩,⟨⟨(R u84 Z1025 84),Z4666,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1813 u103 103),Z5722,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 (R u34 Z2532 34) 49),Z6951,(R u49 (R u34 Z2532 34) 49),(R u49 (R u34 Z2532 34) 49)⟩,⟨Z3319,(R Z7784 u35 35),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3675,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R Z4839 u8 8) u72 72),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R (R Z2081 u72 72) u103 103),Z6170,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2779,Z7177,Z2779,Z2779⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z3990 u8 8) u72 72),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1394,Z5150,Z1394,Z1394⟩,⟨(R u12 Z2257 12),Z6522,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2956,(R Z7365 u35 35),Z2956,Z2956⟩⟩,⟨⟨Z750,Z4364,Z750,Z750⟩,⟨(R u29 Z1509 29),Z5540,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2386 45),Z6818,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3071 64),Z7613,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u84 Z1041 84),(R (R Z4753 u8 8) u72 72),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1850,Z5772,Z1850,Z1850⟩,⟨(R u113 Z2603 113),Z6985,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3384,Z7824,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3729,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1286 93),(R (R Z4856 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2165,Z6250,Z2165,Z2165⟩,⟨Z2820,Z7230,Z2820,Z2820⟩⟩,⟨⟨(R u12 Z515 12),(R (R (R Z4018 u8 8) u72 72) u103 103),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u12 Z1416 12),(R Z5264 u79 79),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R Z2290 u76 76),Z6634,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2986,Z7489,Z2986,Z2986⟩⟩,⟨⟨(R Z907 u20 20),Z4462,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1556 29),Z5595,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u80 Z2479 80),(R Z6850 u35 35),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3102,Z7668,Z3102,Z3102⟩⟩,⟨⟨Z1120,(R (R (R Z4772 u8 8) u72 72) u79 79),Z1120,Z1120⟩,⟨(R u109 Z1905 109),Z5907,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2654 u20 20),Z7039,(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3465⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33684 ok33684)
