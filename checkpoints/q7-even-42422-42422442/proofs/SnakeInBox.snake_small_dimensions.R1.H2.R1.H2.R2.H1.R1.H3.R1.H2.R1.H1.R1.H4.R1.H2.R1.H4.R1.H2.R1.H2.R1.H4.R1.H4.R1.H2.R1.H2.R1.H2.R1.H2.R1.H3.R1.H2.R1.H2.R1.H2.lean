import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s28297 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 57349) (lf 57349)) (node (lf 105014031999119) (lf 94568603549726) (lf 105014031999119) (lf 105014031999119)) (node (lf 12684992669) (lf 135251742646320) (lf 12684992669) (lf 12684992669)) (node (lf 1810645) (lf 891820490707484740) (lf 1810645) (lf 1810645))) (node (node (lf 4899282953) (lf 10940022812) (lf 4899282953) (lf 4899282953)) (node (lf 26940786663461) (lf 116559775957036) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535120453701) (lf 7674638242969750470664) (lf 44535120453701) (lf 44535120453701)) (lf 909415)) (node (node (lf 3288604685) (lf 963880277192015939) (lf 3288604685) (lf 3288604685)) (node (lf 97318524477583) (lf 9371954901322555981888) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966988999) (lf 828752500919402510) (lf 14966988999) (lf 14966988999)) (lf 1144050111280365750)) (node (node (lf 118207768879239) (lf 9371846792941266337816) (lf 118207768879239) (lf 118207768879239)) (node (lf 11437260579116744491030) (lf 882790748645785614) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122610110881943) (lf 882802288551657504) (lf 122610110881943) (lf 122610110881943)) (lf 3178789))) (node (node (node (lf 1597587) (lf 3195235) (lf 1597587) (lf 1597587)) (node (lf 2214830105) (lf 109961766567966) (lf 2214830105) (lf 2214830105)) (node (lf 17114341567) (lf 1071965573368102982) (lf 17114341567) (lf 17114341567)) (node (lf 17114587351) (lf 135254427353158) (lf 17114587351) (lf 17114587351))) (node (node (lf 13624270987) (lf 963857187447791646) (lf 13624270987) (lf 13624270987)) (node (lf 15772016811) (lf 7527172397661583638574) (lf 15772016811) (lf 15772016811)) (node (lf 119311039013061) (lf 1071975467697684488) (lf 119311039013061) (lf 119311039013061)) (lf 7449976939)) (node (node (lf 10134659219) (lf 1144031961552699459) (lf 10134659219) (lf 10134659219)) (node (lf 35737416622125) (lf 139651667968076) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436448841) (lf 738671705165398036) (lf 5436448841) (lf 5436448841)) (lf 140204243271870)) (node (node (lf 18143619768329) (lf 918820090991149084) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653869361651925158) (lf 747682760361295894) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441764505) (lf 1062957271447273504) (lf 119311441764505) (lf 119311441764505)) (lf 3178801))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (node (lf 1400995) (lf 900815587817930792) (lf 1400995) (lf 1400995)) (node (lf 106115624272048) (lf 1107962483273990152) (lf 106115624272048) (lf 106115624272048)) (lf 123709958062288)) (node (node (lf 918820095354028164) (lf 1597480) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 130304007577771) (lf 7527172400960118521908) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928820162629) (lf 792710503452639244) (lf 59928820162629) (lf 59928820162629)) (lf 1067481769849749676)) (node (node (lf 99516071190675) (lf 7084261376612771282968) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691421747) (lf 101165472743432) (lf 3691421747) (lf 3691421747)) (node (lf 8929188018558074372242) (lf 936831191234117654) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3514795)) (node (node (lf 972861642219094152) (lf 8264961085922410414108) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 499763) (lf 14496784416) (lf 499763) (lf 499763)) (node (lf 761931) (lf 7674593222366639472676) (lf 761931) (lf 761931)) (lf 3506491))) (node (node (node (lf 2617434119) (lf 1143997876692082712) (lf 2617434119) (lf 2617434119)) (node (lf 8412526040113556504708) (lf 8264925065921484406828) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747289221) (lf 882780298318970888) (lf 117111747289221) (lf 117111747289221)) (lf 1990819)) (node (node (lf 11745222791) (lf 12215148598) (lf 11745222791) (lf 11745222791)) (node (lf 8707709974640019669132) (lf 112162400469046) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510062301381) (lf 7674737324360576057356) (lf 121510062301381) (lf 121510062301381)) (lf 16577880243)) (node (node (lf 7822230218758660702340) (lf 95667712540696) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702322573461) (lf 101165472776204) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704738771093) (lf 101166075904032) (lf 134704738771093) (lf 134704738771093)) (lf 3408153)) (node (node (lf 85837127663781805736280076) (lf 116558702215196) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1466523) (lf 1071946881670430756) (lf 1466523) (lf 1466523)) (node (lf 1728715) (lf 1107999868548939812) (lf 1728715) (lf 1728715)) (lf 3342663)))) (node (node (node (node (lf 1138821) (lf 3539287) (lf 1138821) (lf 1138821)) (node (lf 999903581552459918) (lf 7084360459103108497438) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592311) (lf 891820488761327684) (lf 4362592311) (lf 4362592311)) (node (lf 1810589) (lf 16510550200) (lf 1810589) (lf 1810589))) (node (node (lf 110511187370117) (lf 89620801191966) (lf 110511187370117) (lf 110511187370117)) (node (lf 3288670247) (lf 139649520484396) (lf 3288670247) (lf 3288670247)) (node (lf 4899528713) (lf 936849886690279432) (lf 4899528713) (lf 4899528713)) (lf 7449927719)) (node (node (lf 5436088329) (lf 1144024264971190339) (lf 5436088329) (lf 5436088329)) (node (lf 131403384971407) (lf 112163608428616) (lf 131403384971407) (lf 131403384971407)) (node (lf 16040730767) (lf 972867688995258382) (lf 16040730767) (lf 16040730767)) (lf 1040507)) (node (node (lf 100615985488007) (lf 123155503644696) (lf 100615985488007) (lf 100615985488007)) (node (lf 1396149973036613654) (lf 1062934733740933134) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 135804116164807) (lf 1062946276330831904) (lf 135804116164807) (lf 135804116164807)) (lf 3326245))) (node (node (node (lf 1409359877) (lf 3309929) (lf 1409359877) (lf 1409359877)) (node (lf 6509830173) (lf 117658348077086) (lf 6509830173) (lf 6509830173)) (node (lf 12819226783) (lf 129756868862060) (lf 12819226783) (lf 12819226783)) (node (lf 17114587295) (lf 1108016366055440492) (lf 17114587295) (lf 17114587295))) (node (node (lf 42333143932939) (lf 10603749406) (lf 42333143932939) (lf 42333143932939)) (node (lf 26941055082509) (lf 8265096203806836424750) (lf 26941055082509) (lf 26941055082509)) (node (lf 972891882211819716) (lf 135256305893384) (lf 972891882211819716) (lf 972891882211819716)) (lf 16040943819)) (node (node (lf 14161207443) (lf 1144037459110920259) (lf 14161207443) (lf 14161207443)) (node (lf 3288703017) (lf 139652204838996) (lf 3288703017) (lf 3288703017)) (node (lf 14027432137) (lf 882786895388737556) (lf 14027432137) (lf 14027432137)) (lf 1040481)) (node (node (lf 1261025489527668744) (lf 7084324429206577840156) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 9076653868811560468630) (lf 91269867290656) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622493385) (lf 134153706717216) (lf 123709622493385) (lf 123709622493385)) (lf 3473717))) (node (node (node (lf 11074183301) (lf 3506559) (lf 11074183301) (lf 11074183301)) (node (lf 29140078338053) (lf 12214255656) (lf 29140078338053) (lf 29140078338053)) (node (lf 614467) (lf 7674485120582419595272) (lf 614467) (lf 614467)) (lf 1925349)) (node (node (lf 918828892453707908) (lf 918841537910636588) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318390243469) (lf 112162266251316) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947140) (lf 936825693675978764) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 140203773485231)) (node (node (lf 86321931657349) (lf 864774695634141208) (lf 86321931657349) (lf 86321931657349)) (node (lf 12282388627) (lf 118757658787848) (lf 12282388627) (lf 12282388627)) (node (lf 1531274456545771540) (lf 7674584207470803320854) (lf 1531274456545771540) (lf 1531274456545771540)) (lf 3293449)) (node (node (lf 237595) (lf 7822284264148849655836) (lf 237595) (lf 237595)) (node (lf 516139) (lf 16375832608) (lf 516139) (lf 516139)) (node (lf 1007711) (lf 972874287541518372) (lf 1007711) (lf 1007711)) (lf 3547567))) (node (node (node (lf 10134560903) (lf 89620666974236) (lf 10134560903) (lf 10134560903)) (node (lf 88859811120685952419553314) (lf 100067101294636) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8412670170696942895236) (lf 134149545656328) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 827461)) (node (node (lf 2214715405) (lf 918841539252813888) (lf 2214715405) (lf 2214715405)) (node (lf 61026184060967) (lf 123157516910646) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306960629957) (lf 6493929531958414721038) (lf 130306960629957) (lf 130306960629957)) (lf 16443662517)) (node (node (lf 47830836387863) (lf 7084369463003828371480) (lf 47830836387863) (lf 47830836387863)) (node (lf 101716973625493) (lf 118757658820620) (lf 101716973625493) (lf 101716973625493)) (node (lf 8117540287063797563540) (lf 118758261948448) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3375389)) (node (node (lf 990878240020267148) (lf 139648446742556) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575917) (lf 891803996086911014) (lf 4362575917) (lf 4362575917)) (node (lf 1810525) (lf 972874287675736102) (lf 1810525) (lf 1810525)) (lf 3440973)))) (node (node (node (node (lf 1138823) (lf 3473755) (lf 1138823) (lf 1138823)) (node (lf 35736342749213) (lf 9371756724247253647390) (lf 35736342749213) (lf 35736342749213)) (node (lf 4228309023) (lf 118760409694235) (lf 4228309023) (lf 4228309023)) (node (lf 8523604055) (lf 1098987173883461700) (lf 8523604055) (lf 8523604055))) (node (node (lf 900803497552822404) (lf 810737553727979550) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 2751766537) (lf 98967723868206) (lf 2751766537) (lf 2751766537)) (node (lf 5436416009) (lf 7674728314962298044424) (lf 5436416009) (lf 5436416009)) (lf 16040911015)) (node (node (lf 10035389081661311385608) (lf 13690830915) (lf 10035389081661311385608) (lf 10035389081661311385608)) (node (lf 7010555477762724118670) (lf 117661166649416) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040845455) (lf 7231916388498450808846) (lf 16040845455) (lf 16040845455)) (lf 16376496348)) (node (node (lf 7895918115861830975622) (lf 6641539521041959993372) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015777091751) (lf 882790749048438804) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061571270) (lf 107764488110112) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3326247))) (node (node (node (lf 2483134469) (lf 3162479) (lf 2483134469) (lf 2483134469)) (node (lf 53330676293657) (lf 139648580960286) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362477601) (lf 135255769178220) (lf 4362477601) (lf 4362477601)) (lf 6510223393)) (node (node (lf 42334217805837) (lf 107213926793256) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926403915789) (lf 123156980039726) (lf 59926403915789) (lf 59926403915789)) (node (lf 972891882211819656) (lf 7674485122781442850828) (lf 972891882211819656) (lf 972891882211819656)) (lf 1639370194860933196)) (node (node (lf 29139004465171) (lf 5829873772398985314328) (lf 29139004465171) (lf 29139004465171)) (node (lf 106114751783085) (lf 698134917183275016) (lf 106114751783085) (lf 106114751783085)) (node (lf 123159329734856) (lf 7674584206371291693076) (lf 123159329734856) (lf 123159329734856)) (lf 3187075)) (node (node (lf 101715094462601) (lf 8264916049926136627228) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288703129) (lf 107756703186971) (lf 106115288703129) (lf 106115288703129)) (node (lf 1008925627905638600) (lf 1071971067906097184) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3408183))) (node (node (node (lf 1105927) (lf 774708756306296856) (lf 1105927) (lf 1105927)) (node (lf 88255274414894044026257412) (lf 1008918473160097832) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1663171) (lf 1098959682065825800) (lf 1663171) (lf 1663171)) (lf 1925351)) (node (node (lf 2080497671) (lf 13087637548) (lf 2080497671) (lf 2080497671)) (node (lf 130304007577741) (lf 123157382692916) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939107644646129676) (lf 7674584201973245181964) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16040911023)) (node (node (lf 117108257235077) (lf 10200875032) (lf 117108257235077) (lf 117108257235077)) (node (lf 29140480991253) (lf 135250333204488) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704738771155) (lf 1107982275423109142) (lf 134704738771155) (lf 134704738771155)) (lf 3457297)) (node (node (lf 1302683) (lf 7527172387765978988572) (lf 1302683) (lf 1302683)) (node (lf 1564861) (lf 747687708499165220) (lf 1564861) (lf 1564861)) (node (lf 104576584825608356753915930) (lf 118759605174308) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3260741))) (node (node (node (lf 11208351879) (lf 864776894858919964) (lf 11208351879) (lf 11208351879)) (node (lf 100617059360903) (lf 7527172396562072010796) (lf 100617059360903) (lf 100617059360903)) (node (lf 14430052551) (lf 7674584199774221926408) (lf 14430052551) (lf 14430052551)) (lf 6778560549)) (node (node (lf 3288457225) (lf 1008911876090257472) (lf 3288457225) (lf 3288457225)) (node (lf 91277957943850287122169894) (lf 109964048269376) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8117504253868195217548) (lf 747675606019473422) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1103514964915290292)) (node (node (lf 84023517438318590189256710) (lf 7527136356769936703512) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 6936804533563976614036) (lf 135250333237260) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1540282755446358086) (lf 792724797103849504) (lf 1540282755446358086) (lf 1540282755446358086)) (lf 3490077)) (node (node (lf 1302559) (lf 864777994169024542) (lf 1302559) (lf 1302559)) (node (lf 4094009373) (lf 101166882185264) (lf 4094009373) (lf 4094009373)) (node (lf 6241820749) (lf 7674737338654227218470) (lf 6241820749) (lf 6241820749)) (lf 3211601)))) (node (node (node (node (lf 1204363) (lf 3440993) (lf 1204363) (lf 1204363)) (node (lf 53328528793625) (lf 8265006123018195828766) (lf 53328528793625) (lf 53328528793625)) (node (lf 8523341855) (lf 1071964473856475204) (lf 8523341855) (lf 8523341855)) (node (lf 1843423) (lf 1071975471724216388) (lf 1843423) (lf 1843423))) (node (node (lf 9597722763) (lf 864777994370547742) (lf 9597722763) (lf 9597722763)) (node (lf 11745468587) (lf 7527136368864564609070) (lf 11745468587) (lf 11745468587)) (node (lf 110514274869385) (lf 972886380290555912) (lf 110514274869385) (lf 110514274869385)) (lf 843817)) (node (node (lf 1204243) (lf 1008922871206674499) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715618958) (lf 116561923440716) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071978771065159822) (lf 936849887092932622) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 134156258083004)) (node (node (lf 7896026205551422750854) (lf 8264852999531353325596) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802102669463) (lf 1062934734143586324) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061472918) (lf 16510287904) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3457325))) (node (node (node (lf 4630814725) (lf 3309935) (lf 4630814725) (lf 4630814725)) (node (lf 352291) (lf 918828887084204072) (lf 352291) (lf 352291)) (node (lf 869299194305118384) (lf 6493884492663606050824) (lf 869299194305118384) (lf 869299194305118384)) (lf 1013431976714764496)) (node (node (lf 112710479093893) (lf 109955995164712) (lf 112710479093893) (lf 112710479093893)) (node (lf 90673421238059478307651596) (lf 100067638165556) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1925323) (lf 972859992279531532) (lf 1925323) (lf 1925323)) (lf 15906726061)) (node (node (lf 46732801187861) (lf 7895909108658213191704) (lf 46732801187861) (lf 46732801187861)) (node (lf 105564995961004) (lf 85221278220296) (lf 105564995961004) (lf 105564995961004)) (node (lf 16309199059) (lf 1108015260638216212) (lf 16309199059) (lf 16309199059)) (lf 3293443)) (node (node (lf 119307280490633) (lf 7379508363183486566428) (lf 119307280490633) (lf 119307280490633)) (node (lf 101717040857240) (lf 108862053597216) (lf 101717040857240) (lf 101717040857240)) (node (lf 1008925627905540248) (lf 135255903027232) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3359035))) (node (node (node (lf 4764803079) (lf 918841536568459288) (lf 4764803079) (lf 4764803079)) (node (lf 810742502000967812) (lf 15033172008) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681115943860034904130) (lf 738665108095631368) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 1990891)) (node (node (lf 10671480971) (lf 13087653934) (lf 10671480971) (lf 10671480971)) (node (lf 6936768500368374268044) (lf 105565330604086) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724082829) (lf 7674638245168773726220) (lf 114912724082829) (lf 114912724082829)) (lf 16577896691)) (node (node (lf 117110136348821) (lf 8264916047727113371672) (lf 117110136348821) (lf 117110136348821)) (node (lf 1387141674136010772) (lf 85221546655756) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 134705007239381) (lf 135254426959894) (lf 134705007239381) (lf 134705007239381)) (lf 3277077)) (node (node (lf 18143888187405) (lf 8265060165114212745244) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564851) (lf 891802896575283236) (lf 1564851) (lf 1564851)) (node (lf 1810587) (lf 972886382169604132) (lf 1810587) (lf 1810587)) (lf 3211591))) (node (node (node (lf 13356032135) (lf 954848888547205148) (lf 13356032135) (lf 13356032135)) (node (lf 1035927981531652258) (lf 9371846803936382615596) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15503909063) (lf 7674593206973476683784) (lf 15503909063) (lf 15503909063)) (lf 16443547845)) (node (node (lf 5436219407) (lf 13087801408) (lf 5436219407) (lf 5436219407)) (node (lf 97318524510375) (lf 8265096213702441074752) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898083468) (lf 118756785520654) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 140204310323383)) (node (node (lf 87421443301511) (lf 7822320290746845429784) (lf 87421443301511) (lf 87421443301511)) (node (lf 9002857884217955877012) (lf 738675560569667598) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441748167) (lf 118758396182560) (lf 119311441748167) (lf 119311441748167)) (lf 3440927)) (node (node (lf 86441664234464075638292494) (lf 6420241643651337650206) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1581245) (lf 118759068229680) (lf 1581245) (lf 1581245)) (node (lf 15101305037) (lf 135252279689264) (lf 15101305037) (lf 15101305037)) (lf 3424597))))) (node (node (node (node (node (lf 155653) (lf 3408215) (lf 155653) (lf 155653)) (node (lf 855771350710796430) (lf 6641611579735509680158) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1548461) (lf 114361558589520) (lf 1548461) (lf 1548461)) (node (lf 14832803997) (lf 118760410644548) (lf 14832803997) (lf 14832803997))) (node (node (lf 40134926082057) (lf 10469531676) (lf 40134926082057) (lf 40134926082057)) (node (lf 22542605918217) (lf 117659287601196) (lf 22542605918217) (lf 22542605918217)) (node (lf 4899528773) (lf 972874285662470152) (lf 4899528773) (lf 4899528773)) (lf 843847)) (node (node (lf 5436088333) (lf 13423108168) (lf 5436088333) (lf 5436088333)) (node (lf 131403519221927) (lf 139650862661696) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040730823) (lf 7231862345302922264590) (lf 16040730823) (lf 16040730823)) (lf 1144050111280234678)) (node (node (lf 118209782161559) (lf 112160387203096) (lf 118209782161559) (lf 118209782161559)) (node (lf 1396149973036711974) (lf 891797947900542990) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 135804250415303) (lf 891809487940616224) (lf 135804250415303) (lf 135804250415303)) (lf 3195173))) (node (node (node (lf 7158066364012550996100) (lf 3309923) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 35736342732825) (lf 7896125284738862252062) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819292335) (lf 1062963871671484496) (lf 12819292335) (lf 12819292335)) (node (lf 14967038111) (lf 1108015263993659462) (lf 14967038111) (lf 14967038111))) (node (node (lf 7453250302387237781643) (lf 1008895937332641822) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8633859947400709554314) (lf 109962840309806) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455598217) (lf 134154915217416) (lf 114912455598217) (lf 114912455598217)) (lf 16040960235)) (node (node (lf 12013707411) (lf 15033720928) (lf 12013707411) (lf 12013707411)) (node (lf 3288719405) (lf 117661971955796) (lf 3288719405) (lf 3288719405)) (node (lf 6510223437) (lf 747678904554356756) (lf 6510223437) (lf 6510223437)) (lf 140204243140798)) (node (node (lf 18143619751945) (lf 1008892084880736284) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361651925142) (lf 792718756635082774) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622509769) (lf 135253084110880) (lf 123709622509769) (lf 123709622509769)) (lf 3375413))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (node (lf 1466531) (lf 1008901980485435432) (lf 1466531) (lf 1466531)) (node (lf 106115490054320) (lf 639585916024897544) (lf 106115490054320) (lf 106115490054320)) (lf 123709823844560)) (node (node (lf 918828891447050372) (lf 783720904101576748) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130303739125925) (lf 7822320306140008218676) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388872717) (lf 101164465258508) (lf 44535388872717) (lf 44535388872717)) (lf 1957999)) (node (node (lf 117108257235091) (lf 7379409281792660979736) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282405043) (lf 882790748243132424) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 118757322391574) (lf 1744981) (lf 1744981)) (lf 3547567)) (node (node (lf 972878684850667668) (lf 100066027552796) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 499755) (lf 14496522272) (lf 499755) (lf 499755)) (node (lf 1007709) (lf 972868789983297572) (lf 1007709) (lf 1007709)) (lf 3350935))) (node (node (node (lf 4764917767) (lf 734173611149213724) (lf 4764917767) (lf 4764917767)) (node (lf 1368103) (lf 95669054717996) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167502018) (lf 891787497707929608) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 8929278100447367282850)) (node (node (lf 11745353871) (lf 12214362166) (lf 11745353871) (lf 11745353871)) (node (lf 8707709976289488437388) (lf 8265096208204882935862) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323589) (lf 134154915250188) (lf 130306155323589) (lf 130306155323589)) (lf 16309182643)) (node (node (lf 7822230220957885309060) (lf 7084360455804573614104) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 103916265447589) (lf 882790748511567884) (lf 103916265447589) (lf 103916265447589)) (node (lf 134705007206597) (lf 882795691481792544) (lf 134705007206597) (lf 134705007206597)) (lf 3424537)) (node (node (lf 85837127663780156267462668) (lf 117658213859356) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1400987) (lf 792724804284579878) (lf 1400987) (lf 1400987)) (node (lf 1728667) (lf 135254427074596) (lf 1728667) (lf 1728667)) (lf 3408201)))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 1204357) (lf 1204357)) (node (lf 8191210140077751713934) (lf 7379508364282998194206) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592303) (lf 936856480001851419) (lf 4362592303) (lf 4362592303)) (node (lf 6510338135) (lf 135255769415788) (lf 6510338135) (lf 6510338135))) (node (node (lf 83572078723204) (lf 107212987236382) (lf 83572078723204) (lf 83572078723204)) (node (lf 2751782921) (lf 6715425586424339398702) (lf 2751782921) (lf 2751782921)) (node (lf 5436416069) (lf 118759604944904) (lf 5436416069) (lf 5436416069)) (lf 6912794663)) (node (node (lf 5436219401) (lf 954875276826345539) (lf 5436219401) (lf 5436219401)) (node (lf 105015105872015) (lf 9371864833728054919240) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040681671) (lf 8707601871202370748430) (lf 16040681671) (lf 16040681671)) (lf 1007731)) (node (node (lf 118208171532423) (lf 9371954879332323426328) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107957927) (lf 1071941932995690510) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211661586583) (lf 1071953475719790624) (lf 118211661586583) (lf 118211661586583)) (lf 3162407))) (node (node (node (lf 2483101701) (lf 3342697) (lf 2483101701) (lf 2483101701)) (node (lf 53330676293661) (lf 9371909846634584522782) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114325167) (lf 16376332443) (lf 17114325167) (lf 17114325167)) (node (lf 1843297) (lf 135256306712684) (lf 1843297) (lf 1843297))) (node (node (lf 3020136461) (lf 13087522846) (lf 3020136461) (lf 3020136461)) (node (lf 59926672416805) (lf 116559910174766) (lf 59926672416805) (lf 59926672416805)) (node (lf 7969930299079227113608) (lf 639588115048153100) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16040943787)) (node (node (lf 7748434236364146507923) (lf 17046986878) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362477613) (lf 123159664394326) (lf 4362477613) (lf 4362477613)) (node (lf 15101206733) (lf 118757188173844) (lf 15101206733) (lf 15101206733)) (lf 1040449)) (node (node (lf 84122774184073) (lf 7379472334386467536924) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288719541) (lf 96767425511456) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622493337) (lf 135253218344992) (lf 123709622493337) (lf 123709622493337)) (lf 3506485))) (node (node (node (lf 13221666949) (lf 734172511369134104) (lf 13221666949) (lf 13221666949)) (node (lf 55528894341157) (lf 1008911876090232872) (lf 55528894341157) (lf 55528894341157)) (node (lf 680003) (lf 972855593964519432) (lf 680003) (lf 680003)) (lf 1990885)) (node (node (lf 1171471) (lf 1008900880973979692) (lf 1171471) (lf 1171471)) (node (lf 130304007577765) (lf 8265096207105371308084) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344237589254090412032012) (lf 1062926485121400844) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16040943791)) (node (node (lf 99516339658901) (lf 918817891967893528) (lf 99516339658901) (lf 99516339658901)) (node (lf 16308953267) (lf 1062934733338279944) (lf 16308953267) (lf 16308953267)) (node (lf 1531270608053633044) (lf 972867689532129302) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3326217)) (node (node (lf 253979) (lf 8265006121918684200988) (lf 253979) (lf 253979)) (node (lf 1007679) (lf 16509042715) (lf 1007679) (lf 1007679)) (node (lf 680011) (lf 1107982276362633252) (lf 680011) (lf 680011)) (lf 3178821))) (node (node (node (lf 11208302727) (lf 107212853018652) (lf 11208302727) (lf 11208302727)) (node (lf 88859811084653856798556166) (lf 7527136367765052981292) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172895966150788) (lf 135249057284104) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 827429)) (node (node (lf 3288457229) (lf 954868679756505152) (lf 3288457229) (lf 3288457229)) (node (lf 61026184060943) (lf 9371954895824997842998) (lf 61026184060943) (lf 61026184060943)) (node (lf 121509793800333) (lf 828744804337893390) (lf 121509793800333) (lf 121509793800333)) (lf 16443547861)) (node (node (lf 47832447000599) (lf 8264961083723387158552) (lf 47832447000599) (lf 47832447000599)) (node (lf 134702591025317) (lf 1062934733606715404) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834406036) (lf 1062939679260966944) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3391773)) (node (node (lf 990895282651873428) (lf 774706000279437342) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362575901) (lf 936839992360697894) (lf 4362575901) (lf 4362575901)) (node (lf 6510321749) (lf 1107982276496850982) (lf 6510321749) (lf 6510321749)) (lf 3457357)))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (node (lf 53328528793629) (lf 7527091324072197799966) (lf 53328528793629) (lf 53328528793629)) (node (lf 8523341879) (lf 118760410406980) (lf 8523341879) (lf 8523341879)) (node (lf 6376054815) (lf 1107994373138202692) (lf 6376054815) (lf 6376054815))) (node (node (lf 109961364447366) (lf 819744752982736926) (lf 109961364447366) (lf 109961364447366)) (node (lf 3288670217) (lf 9371756733043346669614) (lf 3288670217) (lf 3288670217)) (node (lf 12101424440460528091144) (lf 972885280778911752) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 16577781959)) (node (node (lf 10035389090458612383756) (lf 13691805772) (lf 10035389090458612383756) (lf 10035389090458612383756)) (node (lf 8781505959783715651750) (lf 123158724870216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071978771065159878) (lf 7674638246268285353998) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 16376496316)) (node (node (lf 7896026205551489900690) (lf 7084261378811794538524) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135802505339063) (lf 882786899080019988) (lf 135802505339063) (lf 135802505339063)) (node (lf 8191327264458147414166) (lf 108863999754272) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3375405))) (node (node (node (lf 4630618117) (lf 3211631) (lf 4630618117) (lf 4630618117)) (node (lf 6510092321) (lf 783720896249823272) (lf 6510092321) (lf 6510092321)) (node (lf 11806208975238779502624) (lf 5239505895649074839560) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 12986944728738600452128)) (node (node (lf 95118293049483) (lf 95668450738216) (lf 95118293049483) (lf 95118293049483)) (node (lf 90671650296583557193433100) (lf 9371954891426951331886) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 972891882211803272) (lf 6493920523659648335884) (lf 972891882211803272) (lf 972891882211803272)) (lf 1639370194860933164)) (node (node (lf 29139004497941) (lf 6346382606463792283672) (lf 29139004497941) (lf 29139004497941)) (node (lf 105564995961004) (lf 698136016694919176) (lf 105564995961004) (lf 105564995961004)) (node (lf 1728595) (lf 828759098391920660) (lf 1728595) (lf 1728595)) (lf 3195139)) (node (node (lf 119307280507017) (lf 94568469331996) (lf 119307280507017) (lf 119307280507017)) (node (lf 864792845495992472) (lf 107762541953056) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 8265118743802991411352) (lf 135253889515552) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3424567))) (node (node (node (lf 1006706695) (lf 783715955561054232) (lf 1006706695) (lf 1006706695)) (node (lf 99517413499013) (lf 13690830888) (lf 99517413499013) (lf 99517413499013)) (node (lf 1728707) (lf 1107966881320566792) (lf 1728707) (lf 1728707)) (lf 1990887)) (node (node (lf 3154239495) (lf 810743601377476654) (lf 3154239495) (lf 3154239495)) (node (lf 103915460010125) (lf 9371954894725486215220) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114897932) (lf 1107975677682155532) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 17114718383)) (node (node (lf 117110136316053) (lf 7084324427007554584600) (lf 117110136316053) (lf 117110136316053)) (node (lf 11363464594523139899412) (lf 698136016963354636) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 119311307530389) (lf 1107993270539550742) (lf 119311307530389) (lf 119311307530389)) (lf 3490065)) (node (node (lf 1269907) (lf 7822320292945868685340) (lf 1269907) (lf 1269907)) (node (lf 1548467) (lf 792723704772952100) (lf 1548467) (lf 1548467)) (node (lf 1827037) (lf 135252279590948) (lf 1827037) (lf 1827037)) (lf 3293509))) (node (node (node (lf 13355835527) (lf 878307490923020316) (lf 13355835527) (lf 13355835527)) (node (lf 127005875364007) (lf 7822320301741961707564) (lf 127005875364007) (lf 127005875364007)) (node (lf 15503794375) (lf 1107975677413720072) (lf 15503794375) (lf 15503794375)) (lf 16443613413)) (node (node (lf 5435940873) (lf 1008913531800387648) (lf 5435940873) (lf 5435940873)) (node (lf 91277957880799342247591950) (lf 7822338327135587500096) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8707800064226900869260) (lf 792711602964267022) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 140204310421719)) (node (node (lf 84023517546404981246148614) (lf 8265006119719660945432) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857885867424759972) (lf 698139315632504846) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12617996332616565440534) (lf 101166210138144) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3522845)) (node (node (lf 18144022421519) (lf 900806791724859422) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953559221) (lf 882802294390292528) (lf 12953559221) (lf 12953559221)) (node (lf 6241820701) (lf 1108015261846175782) (lf 6241820701) (lf 6241820701)) (lf 3244369)))) (node (node (node (node (lf 1335435) (lf 3473761) (lf 1335435) (lf 1335435)) (node (lf 4362346527) (lf 105563719991326) (lf 4362346527) (lf 4362346527)) (node (lf 12953575607) (lf 936857584546742342) (lf 12953575607) (lf 12953575607)) (node (lf 17114603743) (lf 1108015263859441732) (lf 17114603743) (lf 17114603743))) (node (node (lf 11476770955) (lf 878307491057238046) (lf 11476770955) (lf 11476770955)) (node (lf 11611234443) (lf 8265006131814288850990) (lf 11611234443) (lf 11611234443)) (node (lf 119311039013063) (lf 1107994369111670792) (lf 119311039013063) (lf 119311039013063)) (lf 827465)) (node (node (lf 1543675923) (lf 14227767363) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959233624260750) (lf 117661435084876) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978771065127054) (lf 972885281181564942) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 2089087)) (node (node (lf 1253401) (lf 86871887822876) (lf 1253401) (lf 1253401)) (node (lf 135801968418967) (lf 1071941933398343700) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798001593970114710) (lf 891820483057057824) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3506477))) (node (node (node (lf 9463472261) (lf 3482023) (lf 9463472261) (lf 9463472261)) (node (lf 417827) (lf 1008900880973791272) (lf 417827) (lf 417827)) (node (lf 869299194305118384) (lf 828739306377019400) (lf 869299194305118384) (lf 869299194305118384)) (lf 1013431976714764496)) (node (node (lf 112711552835717) (lf 109964249595944) (lf 112711552835717) (lf 112711552835717)) (node (lf 90673421238059478307602444) (lf 7896071253637961613364) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1663115) (lf 1107967981100646412) (lf 1663115) (lf 1663115)) (lf 15906676941)) (node (node (lf 83417800140907063963435012) (lf 8264843990133075312664) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12886352046) (lf 738675560167014408) (lf 12886352046) (lf 12886352046)) (node (lf 14295916691) (lf 738672804677025814) (lf 14295916691) (lf 14295916691)) (lf 3350935)) (node (node (lf 119309428007061) (lf 8264952078723155656732) (lf 119309428007061) (lf 119309428007061)) (node (lf 105565532897432) (lf 108859906113568) (lf 105565532897432) (lf 105565532897432)) (node (lf 1008925627771322520) (lf 16510779424) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3391803))) (node (node (node (lf 1543626759) (lf 954846689523949592) (lf 1543626759) (lf 1543626759)) (node (lf 1026919682631049378) (lf 1144037459110920232) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926681079912863791333380) (lf 747672307484590088) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1925315)) (node (node (lf 11745222795) (lf 12080144436) (lf 11745222795) (lf 11745222795)) (node (lf 8707709976289488486564) (lf 109963377180726) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886871749) (lf 972874285930905612) (lf 130305886871749) (lf 130305886871749)) (lf 16443662547)) (node (node (lf 6641530511650192507012) (lf 94568200896536) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101716973740197) (lf 738675560435449868) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510599237781) (lf 1108015260772433942) (lf 121510599237781) (lf 121510599237781)) (lf 3211543)) (node (node (lf 85835946946058649289785356) (lf 112160655638556) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564843) (lf 936838892849070116) (lf 1564843) (lf 1564843)) (node (lf 1827027) (lf 972891879727824932) (lf 1827027) (lf 1827027)) (lf 3227975))) (node (node (node (lf 1122313) (lf 1008895937198424092) (lf 1122313) (lf 1122313)) (node (lf 1035923583015338118) (lf 7896125292435443646508) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14430036103) (lf 972868788104249352) (lf 14430036103) (lf 14430036103)) (lf 16443547813)) (node (node (lf 2214699017) (lf 1144019866924638272) (lf 2214699017) (lf 2214699017)) (node (lf 97318524510351) (lf 116561118134336) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027415751) (lf 135249459937294) (lf 14027415751) (lf 14027415751)) (lf 140204310192311)) (node (node (lf 100615985504407) (lf 7896107267041817853976) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857885867424645268) (lf 747682759824424974) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415315) (lf 1071947978161569824) (lf 135804250415315) (lf 135804250415315)) (lf 3473695)) (node (node (lf 86441664369572614550798358) (lf 7379472335485979164702) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12685058221) (lf 1062946279485440048) (lf 12685058221) (lf 12685058221)) (node (lf 1843421) (lf 972891880533131312) (lf 1843421) (lf 1843421)) (lf 3473749))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 999886538786652302) (lf 8264925058224903012382) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1548445) (lf 14497022107) (lf 1548445) (lf 1548445)) (node (lf 1810637) (lf 135253085061188) (lf 1810637) (lf 1810637))) (node (node (lf 79791760605869319544422404) (lf 13087506460) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 2751782949) (lf 123156845821996) (lf 2751782949) (lf 2751782949)) (node (lf 40136939708425) (lf 882806691161735176) (lf 40136939708425) (lf 40136939708425)) (lf 843815)) (node (node (lf 5436219405) (lf 13422362691) (lf 5436219405) (lf 5436219405)) (node (lf 131403519221903) (lf 7822338331533634011208) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027382927) (lf 7305649321597894688782) (lf 14027382927) (lf 14027382927)) (lf 1112522164304265398)) (node (node (lf 100615985488019) (lf 116558433779736) (lf 100615985488019) (lf 100615985488019)) (node (lf 1396149973036711958) (lf 936833944174329870) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 119311441649815) (lf 936845484885409824) (lf 119311441649815) (lf 119311441649815)) (lf 3227941))) (node (node (node (lf 1089541) (lf 3178857) (lf 1089541) (lf 1089541)) (node (lf 53328528777241) (lf 112160789856286) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819292319) (lf 1071971070926241872) (lf 12819292319) (lf 12819292319)) (node (lf 2089183) (lf 1108015264664748112) (lf 2089183) (lf 2089183))) (node (node (lf 1155085) (lf 1008893184392585246) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 8265060175009817395246) (lf 1417261) (lf 1417261)) (node (lf 119310502109321) (lf 135254426845192) (lf 119310502109321) (lf 119310502109321)) (lf 15906726091)) (node (node (lf 14161191059) (lf 15033172035) (lf 14161191059) (lf 14161191059)) (node (lf 3288719401) (lf 123159530176596) (lf 3288719401) (lf 3288719401)) (node (lf 6510223433) (lf 792714901499150356) (lf 6510223433) (lf 6510223433)) (lf 140203706269886)) (node (node (lf 1261025489527685140) (lf 10469310492) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 9076626847213796245654) (lf 135250333319190) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509721) (lf 936857579513495584) (lf 123709622509721) (lf 123709622509721)) (lf 3391797))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 11677319208) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 6493893499862860808200) (lf 565315) (lf 565315)) (lf 106994141370981130044981282)) (node (node (lf 918828892453707914) (lf 878297596391964716) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 130303739125901) (lf 109963242962996) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928820162573) (lf 882782497342226444) (lf 59928820162573) (lf 59928820162573)) (lf 1648378493627318318)) (node (node (lf 99516339626131) (lf 8264852997332330070040) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170899) (lf 891797947497889800) (lf 12148170899) (lf 12148170899)) (node (lf 1531274456545771588) (lf 135249996808214) (lf 1531274456545771588) (lf 1531274456545771588)) (lf 3383707)) (node (node (lf 972878684850667656) (lf 7379562406379015110684) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1007677) (lf 129752774836256) (lf 1007677) (lf 1007677)) (node (lf 778323) (lf 828759099465662500) (lf 778323) (lf 778323)) (lf 3375425))) (node (node (node (lf 4765048839) (lf 711654507528044572) (lf 4765048839) (lf 4765048839)) (node (lf 30239724216359) (lf 7379508371979579588652) (lf 30239724216359) (lf 30239724216359)) (node (lf 7822338331541218279556) (lf 936823494652723208) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1876069)) (node (node (lf 783713206178758790) (lf 1144014369366499382) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1433647) (lf 116560447045686) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 1108015260101345292) (lf 114912724033677) (lf 114912724033677)) (lf 1108019665060905138)) (node (node (lf 1237015) (lf 7379508360984463310872) (lf 1237015) (lf 1237015)) (node (lf 103916265447573) (lf 891797947766325260) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704470204565) (lf 891802890870751264) (lf 134704470204565) (lf 134704470204565)) (lf 3473689)) (node (node (lf 103914386137229) (lf 123155772080156) (lf 103914386137229) (lf 103914386137229)) (node (lf 855787295240175770) (lf 101166211096614) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1663131) (lf 1108015261711958052) (lf 1663131) (lf 1663131)) (lf 3375437)))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 1335429) (lf 1335429)) (node (lf 18144022470681) (lf 8264952079822667284510) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362592287) (lf 936856485035114564) (lf 4362592287) (lf 4362592287)) (node (lf 8523620447) (lf 7674737355146901635140) (lf 8523620447) (lf 8523620447))) (node (node (lf 900803497552822404) (lf 774708756708950046) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 26940786647049) (lf 7084360467899201519662) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120437257) (lf 135252279361544) (lf 44535120437257) (lf 44535120437257)) (lf 16577847527)) (node (node (lf 5436219425) (lf 1008918473160097859) (lf 5436219425) (lf 5436219425)) (node (lf 131403384938639) (lf 116561655005256) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040681615) (lf 1107975677816373262) (lf 16040681615) (lf 16040681615)) (lf 1007723)) (node (node (lf 118209782210711) (lf 139648178307096) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107957911) (lf 738675560972320788) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116164759) (lf 134152230141984) (lf 135804116164759) (lf 135804116164759)) (lf 3211559))) (node (node (node (lf 4630585349) (lf 3178861) (lf 4630585349) (lf 4630585349)) (node (lf 4362346521) (lf 123155906297886) (lf 4362346521) (lf 4362346521)) (node (lf 17114325151) (lf 1071986464089030764) (lf 17114325151) (lf 17114325151)) (lf 6510338129)) (node (node (lf 5167620109) (lf 1144001175226966046) (lf 5167620109) (lf 5167620109)) (node (lf 59926672416781) (lf 9371900848231422787630) (lf 59926672416781) (lf 59926672416781)) (node (lf 936859236700815496) (lf 6051171644292049518604) (lf 936859236700815496) (lf 936859236700815496)) (lf 1071986469458493610)) (node (node (lf 1220629) (lf 17046683715) (lf 1220629) (lf 1220629)) (node (lf 4362477609) (lf 139652339056726) (lf 4362477609) (lf 4362477609)) (node (lf 15101206729) (lf 134150350962708) (lf 15101206729) (lf 15101206729)) (lf 8523620417)) (node (node (lf 101715094462613) (lf 7527046286976412385308) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107974297) (lf 96765278027808) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311307448473) (lf 118761215098912) (lf 119311307448473) (lf 119311307448473)) (lf 3522869))) (node (node (node (lf 13221798021) (lf 89620398538776) (lf 13221798021) (lf 13221798021)) (node (lf 88255274378863047984037892) (lf 12885426216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1614019) (lf 1107963582785634312) (lf 1614019) (lf 1614019)) (lf 1876163)) (node (node (lf 2080497675) (lf 11544059948) (lf 2080497675) (lf 2080497675)) (node (lf 103915728511117) (lf 116560312827956) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827885064449117683724) (lf 134149814091788) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 17114718439)) (node (node (lf 117108525703317) (lf 963853888912687128) (lf 117108525703317) (lf 117108525703317)) (node (lf 8929043885775664726162) (lf 1071941932593037320) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1531274456545656852) (lf 1107975678353244182) (lf 1531274456545656852) (lf 1531274456545656852)) (lf 3375377)) (node (node (lf 221203) (lf 105563585773596) (lf 221203) (lf 221203)) (node (lf 417835) (lf 16510050336) (lf 417835) (lf 417835)) (node (lf 1007699) (lf 891813892295540772) (lf 1007699) (lf 1007699)) (lf 3195205))) (node (node (node (lf 13355786375) (lf 819740898585133084) (lf 13355786375) (lf 13355786375)) (node (lf 88859811120682653817520134) (lf 8265006130714777223212) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027736542807803314182) (lf 6493992579054663139336) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 7315693637)) (node (node (lf 5435940877) (lf 963875879145463872) (lf 5435940877) (lf 5435940877)) (node (lf 61026049777679) (lf 139650191573046) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886822541) (lf 1107967981234864142) (lf 130305886822541) (lf 130305886822541)) (lf 16443547829)) (node (node (lf 47832447049751) (lf 100065759117336) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702591025301) (lf 1071941932861472780) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002017000365523092) (lf 134151424737312) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3440925)) (node (node (lf 990895282651873420) (lf 783713199668396062) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4094074925) (lf 118758397141030) (lf 4094074925) (lf 4094074925)) (node (lf 6510321741) (lf 936849888703545382) (lf 6510321741) (lf 6510321741)) (lf 3539277)))) (node (node (node (node (lf 1335431) (lf 3375457) (lf 1335431) (lf 1335431)) (node (lf 2214846489) (lf 8264961087021922041886) (lf 2214846489) (lf 2214846489)) (node (lf 4228243487) (lf 118760410144836) (lf 4228243487) (lf 4228243487)) (node (lf 8523603999) (lf 972891881875308612) (lf 8523603999) (lf 8523603999))) (node (node (lf 109961364447364) (lf 819741998096760862) (lf 109961364447364) (lf 109961364447364)) (node (lf 1400875) (lf 8264961095818015064110) (lf 1400875) (lf 1400875)) (node (lf 114912455614661) (lf 1107993269600026632) (lf 114912455614661) (lf 114912455614661)) (lf 16577781927)) (node (node (lf 10035389090458612383752) (lf 1144026463994478659) (lf 10035389090458612383752) (lf 10035389090458612383752)) (node (lf 8781442908838841073806) (lf 139651399532616) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 999913480043151502) (lf 972874286065123342) (lf 999913480043151502) (lf 999913480043151502)) (lf 16376365244)) (node (node (lf 7896026202252887867526) (lf 7526983236581629083676) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107859607) (lf 891797948303196180) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571222) (lf 114361557975072) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3391789))) (node (node (node (lf 2483200005) (lf 3244399) (lf 2483200005) (lf 2483200005)) (node (lf 303139) (lf 864785690750451752) (lf 303139) (lf 303139)) (node (lf 106115691389105) (lf 630578716770140168) (lf 106115691389105) (lf 106115691389105)) (lf 123710025179345)) (node (node (lf 112710479093899) (lf 107215269134376) (lf 112710479093899) (lf 112710479093899)) (node (lf 90673421238059478307651620) (lf 139649654702126) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1679563) (lf 972858892767887372) (lf 1679563) (lf 1679563)) (lf 13429720636300764741676)) (node (node (lf 46731190542357) (lf 7084252369413516525592) (lf 46731190542357) (lf 46731190542357)) (node (lf 105564995961004) (lf 698139315229851656) (lf 105564995961004) (lf 105564995961004)) (node (lf 5839167571) (lf 118759605043220) (lf 5839167571) (lf 5839167571)) (lf 3219847)) (node (node (lf 119309428007063) (lf 8264925057125391384604) (lf 119309428007063) (lf 119309428007063)) (node (lf 105565532897460) (lf 107760394469408) (lf 105565532897460) (lf 105565532897460)) (node (lf 1008925627905638552) (lf 16510550048) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3473719))) (node (node (node (lf 1543577607) (lf 864780748853870616) (lf 1543577607) (lf 1543577607)) (node (lf 125906229502117) (lf 14227767336) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 675614713043927048) (lf 1613893) (lf 1613893)) (lf 1892547)) (node (node (lf 3154370575) (lf 864786790463569966) (lf 3154370575) (lf 3154370575)) (node (lf 130304812884133) (lf 139650057355316) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724082885) (lf 1107976777193799692) (lf 114912724082885) (lf 114912724082885)) (lf 1144045712696983726)) (node (node (lf 99516339626117) (lf 7379472332187444281368) (lf 99516339626117) (lf 99516339626117)) (node (lf 1387141674136125476) (lf 698139315498287116) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 134704470319301) (lf 1107994370051194902) (lf 134704470319301) (lf 134704470319301)) (lf 3358995)) (node (node (lf 1269899) (lf 109961632350236) (lf 1269899) (lf 1269899)) (node (lf 1548459) (lf 101166076878884) (lf 1548459) (lf 1548459)) (node (lf 1810643) (lf 7674728330355460833316) (lf 1810643) (lf 1810643)) (lf 3342661))) (node (node (node (lf 11208417415) (lf 918820090991370268) (lf 11208417415) (lf 11208417415)) (node (lf 127005338427527) (lf 7896107278036934131756) (lf 127005338427527) (lf 127005338427527)) (node (lf 13490512007) (lf 6494001586253917896712) (lf 13490512007) (lf 13490512007)) (lf 15906676933)) (node (node (lf 3288604687) (lf 12886237248) (lf 3288604687) (lf 3288604687)) (node (lf 91277957943850287122169870) (lf 8265060184905422045248) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898132620) (lf 101164599476238) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 140204310421687)) (node (node (lf 87421443301523) (lf 105563317338136) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002857885867424759956) (lf 698140415144149006) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1540282755446358038) (lf 891803990382395424) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 3359007)) (node (node (lf 52229017165847) (lf 963857187447570462) (lf 52229017165847) (lf 52229017165847)) (node (lf 12953559213) (lf 891809493645049904) (lf 12953559213) (lf 12953559213)) (node (lf 6241755165) (lf 936849889374634032) (lf 6241755165) (lf 6241755165)) (lf 3375445)))) (node (node (node (node (lf 1597579) (lf 3490145) (lf 1597579) (lf 1597579)) (node (lf 6509830175) (lf 7527172388865490616350) (lf 6509830175) (lf 6509830175)) (node (lf 12953575599) (lf 118760544624710) (lf 12953575599) (lf 12953575599)) (node (lf 15101321375) (lf 972891882009526342) (lf 15101321375) (lf 15101321375))) (node (node (lf 13624254603) (lf 918821190502998046) (lf 13624254603) (lf 13624254603)) (node (lf 15772000427) (lf 105564793733166) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614601) (lf 972891877848776712) (lf 114912455614601) (lf 114912455614601)) (lf 598057)) (node (node (lf 5570224147) (lf 1144030862041055299) (lf 5570224147) (lf 5570224147)) (node (lf 1450033) (lf 123158993305676) (lf 1450033) (lf 1450033)) (node (lf 1071978770662473870) (lf 1107999867072544782) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 14093884496544365527102)) (node (node (lf 18143619768341) (lf 774704900767809564) (lf 18143619768341) (lf 18143619768341)) (node (lf 135801968320663) (lf 85222217744406) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509781) (lf 936856480001851424) (lf 123709622509781) (lf 123709622509781)) (lf 3359023))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (node (lf 1351843) (lf 11543085096) (lf 1351843) (lf 1351843)) (node (lf 106115624304824) (lf 7674476113383164837896) (lf 106115624304824) (lf 106115624304824)) (lf 123709958095064)) (node (node (lf 112711552966797) (lf 123158389325864) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292645) (lf 8265006135112823734324) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 738667307118886924) (lf 1679437) (lf 1679437)) (lf 15906676909)) (node (node (lf 83418980840614172431630340) (lf 85772107743256) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12886352044) (lf 747682759421771784) (lf 12886352044) (lf 12886352044)) (node (lf 16309215443) (lf 101165136347158) (lf 16309215443) (lf 16309215443)) (lf 3449251)) (node (node (lf 119309428007049) (lf 98966515908636) (lf 119309428007049) (lf 119309428007049)) (node (lf 105565532881048) (lf 114359611818016) (lf 105565532881048) (lf 105565532881048)) (node (lf 778333) (lf 6494001601647080685604) (lf 778333) (lf 778333)) (lf 3440955))) (node (node (node (lf 2617368583) (lf 10939990040) (lf 2617368583) (lf 2617368583)) (node (lf 1026915284114751620) (lf 17046683688) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681115941660810297348) (lf 792708304429383688) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1925283)) (node (node (lf 96217938911367) (lf 1144013269854871604) (lf 96217938911367) (lf 96217938911367)) (node (lf 8707655931444491223180) (lf 7896125297933001785398) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 112713566560397) (lf 936849886958714892) (lf 112713566560397) (lf 112713566560397)) (lf 16443662515)) (node (node (lf 7822122132367603810436) (lf 7084333434206809341976) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101716973740181) (lf 747682759690207244) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704738771141) (lf 747687700647411744) (lf 134704738771141) (lf 134704738771141)) (lf 3277079)) (node (node (lf 85837127537679366701088780) (lf 9371864809538799108124) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564827) (lf 118758262923300) (lf 1564827) (lf 1564827)) (node (lf 1827019) (lf 8707800041680603316260) (lf 1827019) (lf 1827019)) (lf 3260743))) (node (node (node (lf 2751668233) (lf 1008892084880957468) (lf 2751668233) (lf 2751668233)) (node (lf 1035927981061849222) (lf 8265060173910305767468) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8486466154191170060422) (lf 828759097586614280) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15369543845)) (node (node (lf 3288440841) (lf 918844280247222339) (lf 3288440841) (lf 3288440841)) (node (lf 131403519221931) (lf 117660629778496) (lf 131403519221931) (lf 131403519221931)) (node (lf 16040730827) (lf 6125057700878335901710) (lf 16040730827) (lf 16040730827)) (lf 135805189939383)) (node (node (lf 118208171548823) (lf 8265042148516679974936) (lf 118208171548823) (lf 118208171548823)) (node (lf 1499191) (lf 792718756098211854) (lf 1499191) (lf 1499191)) (node (lf 119311441748119) (lf 135251070599200) (lf 119311441748119) (lf 119311441748119)) (lf 3490079)) (node (node (lf 86441664369572614550798350) (lf 7527046288075924013086) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12685058205) (lf 1071953478740197424) (lf 12685058205) (lf 12685058205)) (node (lf 15101304989) (lf 135254427172912) (lf 15101304989) (lf 15101304989)) (lf 3490133))))) (node (node (node (node (node (lf 1106053) (lf 3490135) (lf 1106053) (lf 1106053)) (node (lf 999903581552459926) (lf 95668115193886) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564735) (lf 129754721378412) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 118760544862278) (lf 14832738461) (lf 14832738461))) (node (node (lf 110511187370119) (lf 1144000075715338268) (lf 110511187370119) (lf 110511187370119)) (node (lf 26940786663433) (lf 9371954890327439704108) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436416071) (lf 891813890416492552) (lf 5436416071) (lf 5436416071)) (lf 7449927751)) (node (node (lf 3288604681) (lf 13423370312) (lf 3288604681) (lf 3288604681)) (node (lf 96218744414351) (lf 7896125307828606435400) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040845521) (lf 7674584203072756809742) (lf 16040845521) (lf 16040845521)) (lf 1144050110474928310)) (node (node (lf 118208171532435) (lf 117657945423896) (lf 118208171532435) (lf 118208171532435)) (node (lf 1396146124410372118) (lf 118757658837006) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 135804250415255) (lf 118759067353120) (lf 135804250415255) (lf 135804250415255)) (lf 3309861))) (node (node (node (lf 872488965) (lf 3211625) (lf 872488965) (lf 872488965)) (node (lf 4362346525) (lf 116558836432926) (lf 4362346525) (lf 4362346525)) (node (lf 17114325175) (lf 135253890130000) (lf 17114325175) (lf 17114325175)) (node (lf 1826975) (lf 135255769677932) (lf 1826975) (lf 1826975))) (node (node (lf 1946263563) (lf 10940039198) (lf 1946263563) (lf 1946263563)) (node (lf 59926403964965) (lf 112161863598126) (lf 59926403964965) (lf 59926403964965)) (node (lf 119311039013001) (lf 1108015259832909832) (lf 119311039013001) (lf 119311039013001)) (lf 15906726059)) (node (node (lf 12013723795) (lf 15033983072) (lf 12013723795) (lf 12013723795)) (node (lf 4362477615) (lf 9371954912317672259668) (lf 4362477615) (lf 4362477615)) (node (lf 1513262256791060552) (lf 101165002129428) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 1148553160883421374)) (node (node (lf 1261025489527685128) (lf 6420241642551826022428) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 9076653869361651826838) (lf 90170355646496) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441666201) (lf 118760543928352) (lf 119311441666201) (lf 119311441666201)) (lf 3424565))) (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (node (lf 29140078370853) (lf 12080021544) (lf 29140078370853) (lf 29140078370853)) (node (lf 581699) (lf 828740405888663560) (lf 581699) (lf 581699)) (lf 1892581)) (node (node (lf 7527046286980775231620) (lf 918828892922937388) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103915728511141) (lf 9371846808334429126708) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928551661581) (lf 891789696731185164) (lf 59928551661581) (lf 59928551661581)) (lf 17114718443)) (node (node (lf 117108525670547) (lf 86871619387416) (lf 117108525670547) (lf 117108525670547)) (node (lf 16308936883) (lf 936833943771676680) (lf 16308936883) (lf 16308936883)) (node (lf 12544200348022960848916) (lf 828752501456273430) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3178761)) (node (node (lf 972878684850651272) (lf 7527136358968959959068) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 516147) (lf 130852286480416) (lf 516147) (lf 516147)) (node (lf 778315) (lf 7674638258362913259556) (lf 778315) (lf 778315)) (lf 3408193))) (node (node (node (lf 9597689991) (lf 878288799225069596) (lf 9597689991) (lf 9597689991)) (node (lf 56628540203047) (lf 98967589650476) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412634141899923931268) (lf 118756382867464) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 893029)) (node (node (lf 1006739465) (lf 918839882200670272) (lf 1006739465) (lf 1006739465)) (node (lf 26941189316623) (lf 117659958689846) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323533) (lf 675618011578810382) (lf 130306155323533) (lf 130306155323533)) (lf 16443662549)) (node (node (lf 30238650343447) (lf 98966247473176) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702859493557) (lf 936833944040112140) (lf 134702859493557) (lf 134702859493557)) (node (lf 9003002018649834406084) (lf 936838887815544864) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3522841)) (node (node (lf 846763051944411276) (lf 9371954881531346681884) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362575925) (lf 882796796832153638) (lf 4362575925) (lf 4362575925)) (node (lf 999920077649821850) (lf 828759099599880230) (lf 999920077649821850) (lf 999920077649821850)) (lf 3391821)))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 1597573) (lf 1597573)) (node (lf 2214846493) (lf 98966650126366) (lf 2214846493) (lf 2214846493)) (node (lf 4228309039) (lf 936856482887630916) (lf 4228309039) (lf 4228309039)) (node (lf 6510338079) (lf 972886384317087812) (lf 6510338079) (lf 6510338079))) (node (node (lf 109960357789828) (lf 783715955963707422) (lf 109960357789828) (lf 109960357789828)) (node (lf 3288670245) (lf 7822230230848925761582) (lf 3288670245) (lf 3288670245)) (node (lf 4899512329) (lf 7305793433487435923464) (lf 4899512329) (lf 4899512329)) (lf 16040911047)) (node (node (lf 10035244966473235529736) (lf 13691543628) (lf 10035244966473235529736) (lf 10035244966473235529736)) (node (lf 131404458745999) (lf 9371900862525073948744) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040648847) (lf 828759097989267470) (lf 16040648847) (lf 16040648847)) (lf 16443613373)) (node (node (lf 6715326495144419672198) (lf 711654505716105244) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802102669491) (lf 792718756500865044) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116066455) (lf 135251741769760) (lf 135804116066455) (lf 135804116066455)) (lf 3309863))) (node (node (node (lf 1409392645) (lf 3244397) (lf 1409392645) (lf 1409392645)) (node (lf 6509830169) (lf 9371954882630858309662) (lf 6509830169) (lf 6509830169)) (node (lf 1581121) (lf 134156257550444) (lf 1581121) (lf 1581121)) (lf 6510338081)) (node (node (lf 5167751181) (lf 94568939094056) (lf 5167751181) (lf 5167751181)) (node (lf 59927477723173) (lf 117659421818926) (lf 59927477723173) (lf 59927477723173)) (node (lf 972888033719779464) (lf 6493893502061884063756) (lf 972888033719779464) (lf 972888033719779464)) (lf 1941613)) (node (node (lf 15944596496403) (lf 17047249022) (lf 15944596496403) (lf 15944596496403)) (node (lf 11215908654132681343016) (lf 139653010145376) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 123709085556937) (lf 135249862590484) (lf 123709085556937) (lf 123709085556937)) (lf 794689)) (node (node (lf 119307280507029) (lf 7895981168451274506268) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115288719513) (lf 12349300768) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709622395033) (lf 1062963868517138464) (lf 123709622395033) (lf 123709622395033)) (lf 3359031))) (node (node (node (lf 7231862348606289805445) (lf 107212584583192) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88255274414891845003001860) (lf 13422362664) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630403) (lf 666607513789169672) (lf 1630403) (lf 1630403)) (lf 1876131)) (node (node (lf 3154239499) (lf 11543273516) (lf 3154239499) (lf 3154239499)) (node (lf 130304812916909) (lf 117659824472116) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344827939109294114947084) (lf 135249325719564) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 140203773452463)) (node (node (lf 99516071190661) (lf 1008889885857480728) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482805) (lf 134150821576712) (lf 1482805) (lf 1482805)) (node (lf 119311307530437) (lf 1107976777864888342) (lf 119311307530437) (lf 119311307530437)) (lf 3408145)) (node (node (lf 1286299) (lf 9371810766343270563868) (lf 1286299) (lf 1286299)) (node (lf 94905178124558540946620442) (lf 16509788192) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 679963) (lf 936849888569327652) (lf 679963) (lf 679963)) (lf 3227973))) (node (node (node (lf 10134610055) (lf 864780749122306076) (lf 10134610055) (lf 10134610055)) (node (lf 88859811120685952352403462) (lf 105564659515436) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 828752500516749320) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7315693605)) (node (node (lf 2214715401) (lf 1008911880586788928) (lf 2214715401) (lf 2214715401)) (node (lf 91276186993368266130636814) (lf 7896107289032050409536) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707854109071898132676) (lf 738668406630514702) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16443416757)) (node (node (lf 84022336846697872777953286) (lf 7379562404179991855128) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 134702322458773) (lf 134150821609484) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 135250936365088) (lf 1761367) (lf 1761367)) (lf 3473693)) (node (node (lf 8117414155484147122316) (lf 810734797835272222) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074909) (lf 1062940781927301158) (lf 4094074909) (lf 4094074909)) (node (lf 6510321693) (lf 972885282792177702) (lf 6510321693) (lf 6510321693)) (lf 3178833)))) (node (node (node (node (lf 1597575) (lf 3408225) (lf 1597575) (lf 1597575)) (node (lf 35736342749209) (lf 100066161770526) (lf 35736342749209) (lf 35736342749209)) (node (lf 8523341871) (lf 1062957274601717828) (lf 8523341871) (lf 8523341871)) (node (lf 15101321431) (lf 1107999870696423492) (lf 15101321431) (lf 15101321431))) (node (node (lf 1006739467) (lf 864780749256523806) (lf 1006739467) (lf 1006739467)) (node (lf 3154485291) (lf 100067235512366) (lf 3154485291) (lf 3154485291)) (node (lf 119310502125765) (lf 7674737322161552801800) (lf 119310502125765) (lf 119310502125765)) (lf 15503777959)) (node (node (lf 10035389090458612367368) (lf 963886874261880899) (lf 10035389090458612367368) (lf 10035389090458612367368)) (node (lf 8781505959783715651726) (lf 8265096220299510841420) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071971074081079438) (lf 1107982274886238222) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 15839494332)) (node (node (lf 7896026205551489900678) (lf 7895918118056491204636) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135802102669479) (lf 936833944576983060) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076770979996205891734) (lf 14497021984) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3440941))) (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (node (lf 319523) (lf 900814488306286632) (lf 319523) (lf 319523)) (node (lf 106115557171377) (lf 6124949611188743929864) (lf 106115557171377) (lf 106115557171377)) (lf 123709890961617)) (node (node (lf 95118293049477) (lf 109962102112296) (lf 95118293049477) (lf 95118293049477)) (node (lf 90673421184014633310388236) (lf 8264961099116549947444) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15772262603) (lf 675616912067182604) (lf 15772262603) (lf 15772262603)) (lf 15906726093)) (node (node (lf 46732801155093) (lf 7379400274593406222360) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879694508) (lf 698140414741495816) (lf 11879694508) (lf 11879694508)) (node (lf 14430150867) (lf 1107994369916977172) (lf 14430150867) (lf 14430150867)) (lf 3260675)) (node (node (lf 101715094446217) (lf 95667980976156) (lf 101715094446217) (lf 101715094446217)) (node (lf 864792845495992472) (lf 108856349032475) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 977398781112287384) (lf 135255768793120) (lf 977398781112287384) (lf 977398781112287384)) (lf 3506487))) (node (node (node (lf 2617319431) (lf 918817891968114712) (lf 2617319431) (lf 2617319431)) (node (lf 125905692565637) (lf 14362001448) (lf 125905692565637) (lf 125905692565637)) (node (lf 46734412161093) (lf 1107967980832210952) (lf 46734412161093) (lf 46734412161093)) (lf 1892515)) (node (node (lf 96217938911371) (lf 11678277678) (lf 96217938911371) (lf 96217938911371)) (node (lf 130303739076749) (lf 8265006136212335362102) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323595) (lf 828759097855049740) (lf 130306155323595) (lf 130306155323595)) (lf 1990771)) (node (node (lf 117108525670533) (lf 7527046284777389129752) (lf 117108525670533) (lf 117108525670533)) (node (lf 1387141674136125460) (lf 666609718919331852) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 121510599237829) (lf 1107999867609415702) (lf 121510599237829) (lf 121510599237829)) (lf 3195157)) (node (node (lf 1286173) (lf 7896125283639350624284) (lf 1286173) (lf 1286173)) (node (lf 1548443) (lf 882795697320525860) (lf 1548443) (lf 1548443)) (node (lf 1810635) (lf 7674737337554715590692) (lf 1810635) (lf 1810635)) (lf 3162439))) (node (node (node (lf 13355901063) (lf 918841536836894748) (lf 13355901063) (lf 13355901063)) (node (lf 819750800901554310) (lf 109962706092076) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127008023060679) (lf 828753600028393480) (lf 127008023060679) (lf 127008023060679)) (lf 15906676901)) (node (node (lf 5436088335) (lf 12885450816) (lf 5436088335) (lf 5436088335)) (node (lf 91277957943850287122137102) (lf 112163071557696) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707854107422429315212) (lf 936826793187606542) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 140204310323415)) (node (node (lf 118207768879251) (lf 9371810764144247308312) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002839869819446395028) (lf 85221680873486) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1540278906820018198) (lf 936839987327189024) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 3408159)) (node (node (lf 86440483642843358226989070) (lf 10603528222) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 12953559197) (lf 936845489918836784) (lf 12953559197) (lf 12953559197)) (node (lf 15101305045) (lf 118759605272624) (lf 15101305045) (lf 15101305045)) (lf 3391829)))) (node (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 53330676293663) (lf 7822320294045380313118) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575583) (lf 1062958374113345606) (lf 12953575583) (lf 12953575583)) (node (lf 1827031) (lf 1107999870830641222) (lf 1827031) (lf 1827031))) (node (node (lf 11476787339) (lf 918841536971112478) (lf 11476787339) (lf 11476787339)) (node (lf 11745452171) (lf 9371810776238875213870) (lf 11745452171) (lf 11745452171)) (node (lf 119310502125705) (lf 1107999866669891592) (lf 119310502125705) (lf 119310502125705)) (lf 1621351947657871400)) (node (node (lf 82814444134824463330082835) (lf 14362001475) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 26941189365801) (lf 9371954907919625748556) (lf 26941189365801) (lf 26941189365801)) (node (lf 1712209) (lf 1108015260235563022) (lf 1712209) (lf 1712209)) (lf 140204243271902)) (node (node (lf 13745439023113) (lf 864776894657396764) (lf 13745439023113) (lf 13745439023113)) (node (lf 7010591510958326464662) (lf 738675561106538518) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441764553) (lf 118760409694240) (lf 119311441764553) (lf 119311441764553)) (lf 3457327))) (node (node (node (lf 11074084997) (lf 3449251) (lf 11074084997) (lf 11074084997)) (node (lf 1368227) (lf 864786790262095912) (lf 1368227) (lf 1368227)) (node (lf 106115624304816) (lf 972854494452875272) (lf 106115624304816) (lf 106115624304816)) (lf 123709958095056)) (node (node (lf 774704907278172292) (lf 1335336) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 97318390292621) (lf 105565196386356) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 747674506507845644) (lf 42336231399437) (lf 42336231399437)) (lf 15906480301)) (node (node (lf 86321931657363) (lf 9371648634557661675544) (lf 86321931657363) (lf 86321931657363)) (node (lf 1466419) (lf 792718755695558664) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 891795194289324054) (lf 14430134419) (lf 14430134419)) (lf 3482023)) (node (node (lf 828746454143238280) (lf 7896026204447548293148) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516157) (lf 14495776795) (lf 516157) (lf 516157)) (node (lf 761939) (lf 828753601907441700) (lf 761939) (lf 761939)) (lf 3473723))) (node (node (node (lf 4764852231) (lf 10201096216) (lf 4764852231) (lf 4764852231)) (node (lf 1026919682161262724) (lf 7084333445201925619756) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926681115943859833552900) (lf 101164196823048) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1990851)) (node (node (lf 10671480967) (lf 864791188510081078) (lf 10671480967) (lf 10671480967)) (node (lf 8707709976289488486540) (lf 8265060179407863906358) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886871693) (lf 118759604977676) (lf 130305886871693) (lf 130305886871693)) (lf 16577880275)) (node (node (lf 7822230220957885309074) (lf 8264925054926368129048) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702591025331) (lf 792718755963994124) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311307415701) (lf 792723697592205344) (lf 119311307415701) (lf 119311307415701)) (lf 3375385)) (node (node (lf 85837127663781805736280084) (lf 8265096193911231774748) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1466539) (lf 1062939682415673380) (lf 1466539) (lf 1466539)) (node (lf 1826971) (lf 1098992669294198820) (lf 1826971) (lf 1826971)) (lf 3293511))) (node (node (node (lf 4899151881) (lf 1008913529384468508) (lf 4899151881) (lf 4899151881)) (node (lf 8486322024707295297670) (lf 112161729380396) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 7231916385199915925512) (lf 1646665) (lf 1646665)) (lf 1892455)) (node (node (lf 5435924489) (lf 954873077803057219) (lf 5435924489) (lf 5435924489)) (node (lf 105015240155303) (lf 123158187999296) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027415695) (lf 6493992582353198022670) (lf 14027415695) (lf 14027415695)) (lf 1144050111280365782)) (node (node (lf 100615582834823) (lf 109961363914776) (lf 100615582834823) (lf 100615582834823)) (node (lf 30239992635415) (lf 101165472792590) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610110881991) (lf 101166881308704) (lf 122610110881991) (lf 122610110881991)) (lf 3522847)) (node (node (lf 86441664369572064459407374) (lf 8264916051025648255006) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548469) (lf 134152231018544) (lf 1548469) (lf 1548469)) (node (lf 14832804045) (lf 1108015262517264432) (lf 14832804045) (lf 14832804045)) (lf 3539285))))))
set_option maxRecDepth 524288 in
private def p28297 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3cda7b2c2371ec93da632f86530b0a11f27b3c00b000e063a7b2c68500c209b21bdc8370eb90dde1bd83d306ed3d8e2fb86170c753a2603c8e888ad70534301856a9ec3186431f4e8f88563a3a7afc5d3084e1c8a0cbc03b011600440614193832e004c0c94f5d98be0a446b04f5b847a011412c4f59896a14520adc12102b502d600c80b51c9d3d5e31e84a70c7d1e6641d87989eab146c28980a101c93d4e41288410fae3c5a7a8c29705e93d3e33e82609e9b026405f420987ae0f4430e82089e9703640114f4987260e3c1f24f4788460e7a7a2c66100453d0e09081909e83191c32486d493b302bc4ec482b8f8620aa79fc41f08793cf639888249be31a0c3428df0849b08d401882b104993c9e09081609e3b3c747938cb10202344a79dc09901c93ce630f85e69e6f02640614f359cd60f94370834c8e0f1b6437847038e06194c3834f33883e10fa731c1d11cc6179a798cf31131208744a34f31842a08bc516427f8d2a09fa763cec7044224f41078946928b174c2eb8512840f189c10346439d8a2512320c6430ba619023d9c83f0f652516798893b041e2512798c21504422662797cf2f1e6208cc10e89409e633cbc4a2821b12e53cbe10a822f045a2862796c2db05c60a6c0604e9188523a420f6c1cf03d93b0e7618f2b846608bc11489349e533ca4116821b044e24c2794cf29126a083c4a04f29842a08844c94f2781ea03a466c4f2581320302791c1d5039e0302790c5390dc93c7e28685e69e3b03dc081810d195d3c6e20e84388e631cc478cc7d708d93c5e345846d888e11b278ac34307c93c4e1bc83bc9e23012c0ae4f0f847e1a443314f0d825215f42a04f0b87ae179a784c69100d609ea783c0671db53c1634f826b1e07391441247a190821e823f7ceef0fdd3c0614c83109dff019c28a47f9907e1fe277ec6d301ca145277dc44d094a3be602084689def198c36f85e69deb27941078a2c9de7111422d4ef18f023bbe42087d69ddb3bb414782891ab93bb66af82851ae13bae11a824c9dd303ec084810719b13b9e033806d0a293b960388ee380f21452770c4450cd2122c22d4edf85820f9276ec6190c751b6e36d85e69db70a6404f80e49db33b6408280eb19ed3b6665580f919913b5e3778714819318a42168724818b031400480c89dab148c10e81129c9710947254ed38c421bec3914ed1839610440b381fa9d9f1bac37386629d9b074410345c18842186c391868d07f217ec38b86a302c5134e30d8eca899b13342e084d29d97108439245758aea3b2639e87789d8f24f410a899a9d8b08bc114821d12613b0e761893b044e25ca761c221045a272a760c6050e2d110e25c86250d8e1c941ed86ac82c71c5438b86d90ce6198a0afc15f0016058a220c23d007e19ec1b5825e812b110c1e884408127025400380929ce7012c2324735800a1cd439944d9813a13640614d75866239ca3b1c83f0ec5350621587269a7f015402b805900a203ec6a08d3f1aea3b0434a8daa9d833afc6c94eb18cd609326a0c0fb01fe01540298eb11a8214146734eb181f603fc02b80511d6235dc34b8ebf1b293ac607d805700a6014475886970f12141467c4ebf847e3afa3c4c44f0f113afe1ca827c9d7b109c3904ebb8aaa158c2f34307813e0c1c0724eb98db20e643824eb786960f9275ac34307413ace09081949d6314146784eaf889a08f402680229d5b14dc2f348318bfe179a2c5c8411061140627d85010b16179a5c5cb8b0bcd3aae3c188269d5319f402684668fa7204c3e9478390861e0a753c6d90e091e262c2849b08f91cee09183e485ff1cec3c440a383aa028a17cc2ff05f20f9209ec13d08b93a962fc84b50a5613c23bac5050a060c5a0a8c1510ee93a8e33b86c09d4308fc13f4e9f824e063a74ec121031d3a6e297863a9c6717f47194e99880207aa0a8c8471029051e0ab81470045050e0a1815100453a5e5fb850517e93a561f286e10e0907ae30181ea9d2714242878da49d23189c0e880e304113a0e0e78e829d1f189436987249d0308fc34b827e905f0fdc21f47d187f210fa3acc1cf1d0104f609e87d1106e1d623d6c83d105d1d0e3a187ac9d1b17ec1ff87169d17210c3e64e898d2e09f2743c8151003211c4004e858ea6205a3cac8450f29201e40f88068e7b1cf44024e79839e39e2741c6071d030fdc0f64e7f8fa6204c3c34e358c0e38d273ec7a7107e1db273cc6091cf139ee3e68843104d39e620281ec9cef191c3804e758d1a1c02739c3f5087139c61d88e369cdf0f7c18d4e6d817207b2735c24104860f92734c29905bd399e3c588410f95399620186bf0e311cfe39f875102251dae3e38753908a1daa3a0c7410ea5398e09482069cc30d5c3e387a5908a1e9272fc45108a6179a72ec5350a91396e29a8574817702ec12982e09cb30d0c72bc29907f60f9272ac3fd029638b2729c21b14411d163a288010ae939461168227126d393e0f681e907fa0582726c3410709392e0e8817b040d392633c84689c8f1e04722c8410f15390e06a8cf28f3f20ec3cf479d908e1e72720c121004538fe0e882089c7b14dc2b54e3b8f8a38e64238774909321243bec81f0ef938de1f984389c6b073c05e8e33880207b23b8c7410ee138c60e480ab03c238be089876b108a1d3a0f5c1cf029a07aa716c1cf03d5) (q (ReplayFast.packedGroup 6 0x116c7c98e890ce63772054c11b006e19a4341844700a22f6c1a7846d0fb2210c3e687330eae116c002813b097a02a46684e8980a22f6c25e84c719a33a246684e6780a23de409e8dd4929b08dc782413d8cd21a0c78c41199bbe34c40288ddb1d66375401b8669037a1a0c2238bdb023211bc3ec88430f9a116c25e813d06fa0ee41dd83f306be25341448dc7086a359c7448cd103ce37840ec8587127125367f3894c827b3fc402881bd12d904660288ddb1d66375401b866900d206f4223856f1eea0df41dc83bb032a37841a781190db2399c2da854302793dd60288ddb037a3fc44b64f0585d23c127b2cf030d3d341e683846e9d6701042528f6c8faf373c028806b0fad3a2616681969a0f3e0434f4c718bc2166a420c23f072e1a5413c47f7896a144a13ec23f04fa09ec1c582f8816b181c05a405198e201441458dc10fee01c46838fb518e11fde6388051051637046e787d79bc21a6e11f8f9c80a331c40018ddb0912375c7ee8c710006123c6ea84891bae11fc34d8de1089a1a4c23e80731a0e014407386751f6633423d0c8450fed1d263b584328007000c6ed426d8db6179c0948540800709b47ee800284db000c6388dcf1fde378413680031d12352403b8dcf18e21a4c1cc8eb30f4109b600187490fae204c6e0878f046e1a14420826c88bb111422e4e899bc231c474480030d263ddc3d04e8980061d24409878f0fae37047b288419bc20df43498fde8faf373c001823f1d120e5c6f047a18006113c7d68dc718e2021401680291eea375469884970abe39cc23e84ed1f06014217dc23704d9000e7d18fe71bc235246388dd700b2373c34184471f4615bc23787df10261e3c7fb8dc1046e09ac7bb800282e31a9c17d400385ca1a0c2238c7100b211bc3eb88410e8e1f6442187cd010a00940018f7502e23e140f880d50f413fde7d68ff91b8d3e961ff83e49f4737846e78fa507323fec7d1427f860609fa7d1cdcf1f860e6406487029d673acc7d14fa59bae35246388f771fee373c6388059010a00b40148dd51a623e946ef4ffb8d1a3f7a7fcc23f072e1a5413e827900e20c0c28b427f80ea08fc1ce827e9f0b3eb46e38c7100223e0c7c280509fef31c402c874b0f863fd63f08ff38d0611b27f6c23f1fd9036e06d80229df308dc77c4fef80ae3fbc11f8dc0900b15c42e88805107e203a7f8c3991bc13fbe02b80551b8235247f6c3951d113fae3348fe98d021a7a7f3c5871bc13f961f9843e9f4b1b6433c8fa49f3b1a547ce4fad9f5a31c27f1c2c507c920ae3a5882b0d3d3f863698d409fbf3a9c6ef4fdd8b0637822a9c5530bcd163e22780770b1e11f228dc4b50bcd145e28b85dd0a3520d641e88349fb70ab433684c71f793f0e0da8fc29fb312d42be4fd78aba16da7eac61b0c7d1ee642387b9079d20de210843e8fbb3f1477d8dd48ebb111c23787dd106e1d743ec88430eae046c0b88173041e0df409d834f07713f4e36c86fe9fa306e401e808c9f9f08fc7444fcd807a022a7e5c61d0c7d3f26698819d1acd11a622684689f8f180c0f44fa18f9a210c0328fa08f433cec683478b8f421e2a7d9c44d008e3eca7e2c5611bbd3f0e2c3839903253f061b685610de10d961b2835d07c93efe25a85189f7b1a8435a4fbb8dc20f92103c2071e753ee608d81729f6f195432b80229f6b03bc6b34fb389da119a7d8c6870d893ebe343846c9f5b041c6b342fb85f60b0404f82a29f5701642364fa98dba0f927d3c5dd0c7d208642188210c891c3e360870f1dbd3e962b2836d0de13e8e69881a31acd3e863ec8f169f3f1a8c3604f9d872e09f27cdc445005a1172759c1ad1d653e4e36c8f929f331d4c3bb4f9785420f927c9c6f10a8615747c94f95846e1a2c1364f9388ba3752137c23f04f901461378d6700a23e4c07784891a0e01cc6eb405184de01447c9cc711bb63e467bc8dde9be306f404940519ace01440778d0700e201cc6e08df11bae0a2c78ccf1910823e3e412869e9f1310b43148ecc9ee3001c00b86790aba11a2137c0511baa09bc638802d091e359c0778d0700e201cc0378dc11be2375c6a4828b1f1206847b842cd859a0afc1f24f8d9d161f62137cdd500da09bc01b8d311b9e06dc04984a91bbe3d4e00380130ab315841b6816084df37540368dd7090601ac6e08df11bba01447a982891b9e371c7c68cd11f1e024c2548de100da375c0358df100d2120c0338d671f1e024c6e08bdb04de10dc21a82031bbe15642d18f308ab33e442da86430ab215847164f918db2005400b85a91cce0eac37886470c9217ec0b14e678e061c1434684d284df08dc2228051000e00441de83bb06fa0d0c1c982031e520ff41f282bf01860ccc25e82e508b6399c1374f8f837a376a7c6c445098e116c7c5c7310f953d4e2418f531f13120c34f4f878cb21b527c2c2d1018612f42768dd5005a116a7c1c0070022199c7c1458185a216027c1cddd0cd20b446ea858189da030a2bec5810afa179a7c0ceef10493be6174826a8b33113c24c8ef88b2f165c2ed85989eff168429b85949efb1b6433c86629ef716ec23885b49ef319e42ae8efa9c9311347244f778342359a7bac02b004e33420b8c44708de05c47b9c37b0fb93dc641480851edf204c3a44f6d836601a404843a78d2601b423e43a5874a0f641d34f6b8076) (ReplayFast.packedGroup 6 0x34162e985129a030c343488ea0908b0c34422455b9d5239622a9c55b0aa507ce0f98d051a0202a46864d47875e10e269dc2c508b31a9c22c4d2186860dc2685c69504f534261a58f209a0b07cc68280a91f0635ba682cf831ac1340e2ef85e50a2933f67c68dc0995b01ac6e745658aca11aa22cc09b054507ce6568cfd03e611646848d0b1a0a11fc67f84a51a061a2c1448f4f1cd9342e24f8d08995b008422c8d4690471a1474447f3883e208a22ccd2119fa07cc23f80211a12127c2528d051a06374c65687f30cd2116466847f3897a13040cb82d11a1511663ed87f30fb23a2c22c85270a8618ac2da4d21804237446b28f031a4203dc6ae4d219efa07cc252847f004233443ec844701ee376c6b18d21007620440098d610ab235b2690ce8b1a76348401b8ee1097a13046b54f5389823b82781cf53037a3c0a6b2c1f300423d4c24f8d651f0703dc0104f7d80423d4e07b8d689ba300840348dd11022376a6b5cd6b05a2065a656cf5319593dde21383e49eeb116c1dd4f738bf61c427b6c38d03293da63df87689ec7107421e4e899d1239ca7a9cfa11cb13d3e4128f179dde3342786c6291c7d39660198e5883e707cc0494e6585ce09aa6a3c0f701f2357a1bdc06b012107ce0f981bd1a0207cc1bd8e65037a351c75f8a209e130fdc7164d4b868a04aa0f9ce6506f6342475f8d4b03e62882782c06b011d3c0e07b8d609da700cc3418e591f1a11ba683c3031a0d392630e82049a77017411b8d21197a34ec08d802f012e1cd26f1c5651c9107ce0f98d689baf18a41054dd3837a34021bdc0211ba60dea6e6cbd90bcd0dee6eb81bd1b9900161bd80049ba70e9c6e981bd1bc53afe31382049a8f351c0f98d609d63130c7794ddb9bb633bc0768cbc9ccb39940058069107637460d881b31ba13aa673d8e6c9d133c0c7364e819cda19a401b88271d161172732cf6d1cc939ce02e82e70d0a09aa736c6690d3d399e347847c9b9b121c6e64e6580d237440d880909cb3130c7704de180be3782727cdd519a138ce33a84669c63176c2f085149bc3334434582e71ba9377e30e8e3e9bbb17f40f44ddb81ee040c6564dd98bf218fa6ebc4871bb137563f0839304d5373e28b884786062116348827a8b7316dc2dc85f71ec120fe30c8f58907b189c2168e3e907706440ca84251047189c71f481f8d2e11f2387c6730e1d09b672f826c8a37126428d481d839e393a409c3f11c6105be342816e80a3113402848118076022a407c067011515660dd8558901b11347be480b846a3ac22e0c5c109a5077e0e481de83ef072c0fb41fd839607f23e4c6071cd9094611a8250849f08d412741e1839207820f1c1c903c5076e0e481da83bb07240ee4459888a116222fc44508bd07fe0e581fe83f7072c0fd41f9839607e2237c44708dd09ae11b826a84d308dc134471d8e121c723bfc7c90efd1dce3e487728ecf1f243b347fd903e20723e1c81f0ff91d2e3e1874a8e73204c39c47df90261f7a3f5c83b0fd51d4641d87508f4f20fc3d347bd908a1ef239bc8450e6d1f9e42287e68f7f211c3df411f908e047a3d7c8470f5d1fce41e87f28c8b208c32245d1901e17423e0c8110ba11efe40585d08f7b20342e843cf8f820f3a3ddc7bd079d1d563df83ce8e6f1eec1e7411f8eaa047a002c73700091ce639c80049b8f073c7e34dc180be3eba6bac1bb1ea5359e2ce8f629a9301dc7b443a7889e0e9a698c23d1e9d341e11f8f08849b19bc126445388a63c32668c0651e2d2f6e2268e72929b10746ba484380ea3afa3c4c0770f110c1e03883068fbb073c719412b83a604aa151c241054509ee11f827a84f308fc13c41e7839e079a0f4c1cf03d107be0e781ee84c308f4130425f847a097a12dc23d04b5097611e825c84ef08fc13b4465889a1192235c44d08d511f6227847c869b090c1a6454188a6150212cc23d04b108160e8820484170744105420383a2080a233c44d08cd118e22684628faf18947f0458f8d26163a0b8c24102e11f362138ed28f2301e4740475d889a3aa22b1c6051cc901462728466804301446eb802100ca1f5c6e044378a6e1642171c1750045014602884371bb50b7616e83d505c515562eb85188a37010422786790b32119c2b185550a3510de08c8de082df0a244a64119893e113c2c183a68043376c6e781190042066c6f0858707323f0c38183bb0c523fec7654119804235247e48ddb0232371c010819b1b9e37847e28ddf0db20db47e083bd02be19cc21b86090e2d04660288dd702de120c08c8dda82df35243eb8dc10eba05bc6ed475d9bae0a240108683088e3fd43e187911f2a05ac68347578ba6175c28a47338cea3eca22dc4231cb100860108dda815301ac34d40218152373c6f080211bbd0e4e3e18790804301440dc803d0ac20db436c855902be3f04010801f080a1824323864902c50d9e1c583e482df014433286690fb902a66eb80511bb602a424181199f223752054cdcf1bb61f5c6e08d311bae04646a48ddf00a206f43418bdb1ef2375401b8e670512371c054837d04ca0ee41dd8de106ce0d7c21a83e51ace05bc3ae837d0ade05b438180c9128d05be17e8960815301440de8de112da0e3c1c98237015104ee0f8846d1ee605ba054c0511ef237546f080370cd206f43418447015211b43ec88430f9a))) (q (q (ReplayFast.packedGroup 6 0x40ee2fe900ca06b17f481a50398c2605b472d50378c3618f281ac7dd1c5a010c059813f004540ce0dd863ca0631044309816d03fe40be1c2902d8f661de2815c69104f13fc630d8ff0a017402c729ce5315e140a63468162a04f186c31d50258ee61ffa805d00b20470874589502188420fd421f900f9cf21824807501f87ea0cc47ff501d8a6e164a80dc2650705402e8059019841e275280bc5fb2019405630b85a50c79402e8059011a02217f41fa8e2d012a404e0dd900ca02317f41fa8fc9201f0b4438b500d8c3218f2805c21512fd1ed63cf87b4a013106c21f50078c3a392a802c6db0de1400e09981dea003171c267415982b238b27ffc41d087d3ff620e83169ff717f47844ff982d60e127fbc3410f713fbe30b8fee9feb04e40f14ff18bee18f27f7c59d0c793fa63f5876e9fcf19ec12d4fe1934a254410689f69fbf1d4c3b04e3788360eac71b4fdd809209627e6ca010162266a7e4c5fd0eb13f1e2fe81ec9f8b106c1d7843c9dab02bc06a832303fa3b547dfc7510ef53ed6211836706353e563388f949f6700fc12e4dcf824206bc0218dce9c8301bc7204fa58de20d0c7d24d3f9a3e0f92680c0711a011d5669f808489f31a1402b84f905f60d0420782f50f3e1d5269cc68505a719ac34f4005800a0b4c2848d389c57186c3914e298cfa1284028484580e22112713c6590de138963dc87930571388e022825c8aff19f42bf4e1b8c4638fa705c6dd069937fe33e804d032d37ce02384649bcb19ac7ca4db78cfa01342354d1f8d560a8a169c2d31a3d356e016808499cb196432486f0994f19ac3408f391f2930c63358fe8901f01241b78f908e970dac12f457f809a11a2002c005186233922bcc4fb012315fc2bc85e6800b00146538091092212242478e251c46386c33286791c5502460488e2305a6347c3a5880e85a700141698ca69a7338943a5c0051be6329a332c49500a102460028ca700b238a434080910cca011c70d86691e3119967148005194e01643408db708da19947128005194e016404887e10e96379404281a10346382c6ad8d391c4e04842ac8e2a9bcb0014653802b005a379470d867d00a212847134665800a329c02c8e2901223ebc332866b021637947448dfe9f5f1a0478c4de38096378a028c04700a11f063f587c09df31a2477c436986d2097a758c6711de51ab63388eb0896f12dc3564fa386860e8a781c5fb0e2d37ce0848db6827701e413e40919c5204ec0484c31800a329c07d8db68277001c0048005194e0a2c3408293052237cc7058dff1bca013402480451c3634e4672848f1862388c09d8d5b072a09dc18080e71a3d04ee0028ca700b2067c08d80e71a3e0c0413b80e506fa04ea618c005194e0a446f282931bfe382c1458df318621a5c13e82c706c6096c33d8e2a812302447818ce49f433e7413e864704be09741ad82bd05f20f941c882769f3b0b1c1b182589e431a5c13d4f03800a329c61880e71a3e0a2c14982911be6382c6ff8de500e20c0413b827b07160e44323825f04ba0d8c6edc2bd07c902460028ca701220a446f242d381de36da048c005194e382c048828b1be502460028ca7186202441498dfe81230b4c164825d1eb6191c324835b04fa0be4008827905460e441f24005800a37fc7138e0b037a376c01d8091051237cc035808a85a70d8c16940919c4e376c0488e2300da00ec70581bd1e0502463418e271c1606f40028dff1e42024403580671be6347c7398e45104a3eb47d140919bb600ec7138e0b037a02447908e2708fe129c2528e251c363eb47ce8fa110493eb6243869e9f47389425380929bb7339471380051bfe376c25381051c493e3625e846d1f1a3bca73dcef31cf61a7a7d0cf171be53e76245855b19ca00ec73688251dde389c035846d00c6356c0d9808a9f2b00c41548eea9e43389c3348f209f271fe42e84f918cf6097a7c2c17702553ce63c188270d3d3aa629b8f389ad71f5417f824e9acb01a40454cad9e9e1a7a169c2d304b1203e2828e24832f09bc13d825f08b609720b9c3db05bd00160028ce5101e347c0748db6800b065c6f9806b0076023c6b58004805f19f412e4005800a203c0cb8cad1be500160cb8df300d60014672803b1aca023a002c1971be63f3c1be806b1d5234e44078d1f012e00bc7c2849d103e023c049856f008200fc0cd81831c3637946ad8445046a016c08d800502e53e164078d1f01da38920cbc1971c4d3a26164825c9ba701a40d8808a832f3e147548d391d12129424f84a71c36388c712803719a21f6474587831dc2396425e8ce51f22374c0cb4f91854a0b246f2828510153e1623f8dda9f0701040474f7d8c3e3efa790ce1b1ef238aa781c49f01213aa67138ea91c1635d47154ea99c4e06e47e64d638f06093a407c0671c16203c6b1808a901f3aa46f9880f007e0a146f24ea99c16019c1808277072a0e446b1808b00120394750c6271d99376e6ed80929ac706f4713480f80ce389c4078e1b00821294047480f9c4e203c744847f093e129c7118e250d06358a744cdf11c15203e4078ddb9c4e374e0de8e0a9ba312740474dcf8ac205826e0c14b07fa181c7164d6d807219ac34f88271d161e0c7798eeb097a0a947b54d6b894e389a6b2c49f1c4d358e01d855b19c913e6342828b04d513ce27985d709f1) (ReplayFast.packedGroup 6 0x231e336802505563bac3c087850b161eb446390b316d9231e33684550d421b147ed86b50d0e42bc85e4839907201340208b3a90732d0c01f8bd6891b0a343988025091a2314463866f1dd61e042c583e307ba0b9408580fd16ce2db43ba86a10d8a1a1c5b2448d87c60f74146831705ca074c0ea8eaf021603f45b38b6d091a1dd43508b650d0e0164362846d0fbe20e2246cb63090a12324fcc505184912365b18b65091a14145b348c781fa2d6a359c1d303a2066c0cf8bd5173e0e540c7428d918e27e414686b307ae0f8c16f88c514791ace1498b3a851b0a3c14683d707c60b7c39888c7178e1a84462866f049a1e143d686b2851b27e446388c516b62cc414690b49f7315bc1be8055033e3ee285ac3d707c60b7c51e49f987ae0f8c16f8731118e2f1c46290b5039e074485b8b5305d6269c4fc820f16b142de0ea81d101c942d62ec85e50e62010427b83d707c60b7c4638bc7118a07540e890b5216e09343c287ad1fb603ac0728b80a16f01048598bd6a16b010414788d117ad2f1e46285e50bb22db45f08bc7169a010427b8c19098e0a3c51c4bc796da17940e785d9051a26745e38b9b009613dc60c90b3898e28e25e3cbc716d942c64d68bc783b22f1a463c5d90bca07540e98eaf09ee1cc401f83d707c60b7c85882ad118e23462638a7e918f0ab45a1829314791cc61eb83e305be23241eb83e305be1cc446281d303aa2342462c8c5216a2daa462c2a9055a2f7a398c73107ae0f8c16f85e503a60f742ec81d503a22fec5af8bfd17a6231c15884f7089a008c11f831317c6231417680e516f91cc61eb83e305be17940e985d903aa1cc45fd8b5f21662f4c15888c709ee1134011823f17c60a1445748c797a60ac40e981d5118e13142638bf717e61134011823f0c9e2f8c23384a3167e0a0c45750b387ae0f8c16f88c88e630f5c1f182df11920f741eb83e305be42dc3988311216617940e985d903aa430415690bf118a008c22684f7118e131c5f382e7170143065ae8b5316b60b9c15588c4a17f42cc15683d707c60b7c85988af216e074c0ea90c3055a234646890c09193074c0ea88c88e6342cc1eb83e305be42dc2f285d90a1213d439890bf21870a245ae50bf83a6075415688c7217a13147578beb05020082398c50f0a12074c0ea90bf055a231c85e84c5089a3abc5f58c1b0046008434580650c9e0934233878108fe1cc285fc50903a6075485f8b5b0556231c85e844d2183233401150bf8a12074c0ea823d1d5e008c85e89129193097411e864d0045231e0e981d5118e232401150bda17a13142608b62a17b2d9c2638c0ca1730a3c1448bd0a1670f5c1f182df216e074c0ea8b6b17de42cc011823d17be0aa414088aea1670f5c1f182df216e2fbc5b585e50bb2113422784f7182e307c019868b00ca42cc5ef82a90ce20a044648eeb09861e046118e451cca14245c450b783a6075411f80230c9a42dc5b590b904ba2f7a85cc2a9051e22c285bc5d90bca113427b90b9216d42ee79c880aa1730aac46850b78c9a113485b82ad1192131c12e8bd6a16f09745ad48c583a6075446288c3004542d61558b5aa167193412e50b196de19ec8568b60a15f14145b241f982d207e276bc60107fe3b5a6ffc69700f237fa849c233212542b61b5825aa15702c40f050a98cea19cc2b346a98d52179a853c241047e0c42852c5ef2005422673c804320f1062e0c3818b00450dbe1b79088a1471ba43768662a1430ca403e8116831b1094311818d1d99427e32986470de142762f782292129426e311817d04094266311817d1d99425e212818904050f0e33c8de308d202e605c81ee857717842ee8594856f0aec1e182b698e3187c638851ca12b0fc405581e0a12708a410e8992a12308a4437508f8af6179a83cc60920f142363128722a11718242028714a09f182482750898cf6098218cc6091ca90c5618c83db0629371e0a68dc6a0cb0ff4832500b863e0a5c15c4e53a016394a843c5fd0c7d41ae37d906aa10b17f472a50838bf63f5283cc4051c59415e0529052a047101473c84e71d81402e1fc900aa0331084837500ba0164064510500ba016288482b90230bfa38b480980950bfa38b40a5812d1f92029418e8a77149e2b141f6824706b21ea43cc90790e2d420634a8278a0ff14fc095507d8d5e41c283dc41d066d41e635782baa0ef00f4047507587f23f12839c3f71f8918ee295863aa0e30fe438b50338bfa0fdc71684210c3640cc21e506f87e60ec421e506d80e209da835c18307453fc62d58ff0a0d3108421e50678c423b2a1acc3ed048e0d62051c4bb014541960a581e6a0c719dc12e50618e2a1c5c82fc6731c4f389c360505d812214727c3c6531f0d416e09290598dbe1502424c39500ea3a7238ec71d109207fa82bc97f042a288282ac6251d95414e1f68341048e0d4c82282baa0a319dc12d4fef8bee3fba3e1c3cd06a91eae33d86770e311e8e15d904506b1173e1ab87a30f561ee43e185cf0a91413e2028716a09b12d4277504b880a07aa822c7a70f2d1e963ca87a5208941260968546a08f185c31f504585720f341ab50438ce63e7a7a3c2711e8d351e20d8d46a017402c51050418762025281fc09507ea403a814c5fb0806186c21387170e461c9435c90288fff19d423447438e861ffa81ec5fb0e29)) (q (ReplayFast.packedGroup 6 0x2eca1c9c393113e300c34d8c26919339fc77948b58cd63ce2458c4870916302244fc12f020a0e4c5b0869b16e1213e22785128fc300fc46443938fc20e4c427812f10d604145b247e1909e04bc08287e090b3074c0ea844d0082008a3f0c84f025e03e45a943938726213c097810516ba2d6c14084871e9e34e21c9c58b0bca074c2ef81d5047a00fc011844f0a2a213c0ea81d31d5e17942ec84f1047a162c01f802310b204bc0828b6316ba1204345806503aa074407282e508da1f841c9828904d521de1448ba890b3113c2c583d7039e0f740e88b651812130c43b889f177207641068211172a216447481b70871222e11e803f004521ae1f183dd03aa0744072850f0625213e5f5812f0512162c05381d3039e0f740ea81d1177a22c411e8677007e008c12f886b11160834108884f1ce222d2458cb670b1604bc1f183d705b200841548bc703a6075445788b100452f1e0e7803d172e2e6e0ec899c971f394c5d94b8789422f1a5bace4704d50dbe024836e96df07444d04b6d968a120c5a1482d905a123c2488c0c905b2d1c2458b428b172e3c2c5847f025e029c416848f01fa2da45b1867509c6118c2ae8b6e905b162c23f812f014e2cc40758b330a0a2d142418b49168619d427184630aba2d3a2c5c12f105a2e3c5cd80fd0b1528e60298055170e1e245ba458b825e28e42c58b6c947307540e98eaf16c604bc14986811fd628e44128b651dde3eaa5cdcb8f025e20b407e8b9a97ff12842718bc78aba118a5cdc12f05262d6c3358a3916ca1a0c02c8f18971f04bc5c7882c97330c345e84b8f821603f45b34a398a0a04bc07880fd16a526867298b38905b04bc4168b3092970a3c6f2478580b211ba398c6a31e1d1ad61428bd2851b19d4424412f851a04bc35a8b3f007e2f4c1428bf117c602a460046b585162fc45f1869b180104be146873117f22d7c053812f08fe1ad459f848f09222fcc5fb84e30f0a118a35ac04117e6120c2458bab1d2e28e22c2c1d303a216140c8412f851a26b40128bf916be17940e785d90d6a010401f803d025e2fcc5e98b8f17ee13c472c84c30faa0bfc1278bf1037a252c09989a08d6b1ad45af49ad8cd219ac5f9804d17a5255e12982d88e63029c3398bfe851b074c0ea89ad004619340ea81d317f226b4011844f17ea1cc405388c517e6120c0978b3f00b21a0c3348b5f00660a342a18f8b08b90a365fc8731014e07540e989ad0046255c1468bfe935b2d7c1f183d7047a0b644d64a3981d22df24d6c23d17a608fc5f18285039e26ae45780ab10d104be0e884a7025d0a364628bf3089e2fd42418b5f0de20a342538b3f17e20d3c24186690066074c0e8836b0ab22f4c5c78291049e1e1c7b78c010eaa3f0c0cf8ba292af074c0ea865f1e89231633a84a11093138c23347858aba2ffa398cbf716be040c5d5448d83a607547db42ad897a150c1a78e26851b0744097ce531755029e398828d055a2fcc026804117a62cfc14883d707c60b7c398828d17f62d7c1568bf317f201340258b8f00822cfc01280a701fe2fda053cbd3049a1e1c1588235167e073c250878517ea111c02c8489091a26ac09780a70e711e1628280e716f91236246824c855b0a345af8bfb0e620ab41588bd3007e1ad659f80fb17550ab614683d707c60b7c1568bf117fe117e33d90ac855b17642f2845509ee0a345af8bfb098e1cc401283d707c60b7c5e982ad167e013c5f8845f06da2ffa22fc45f03762fe222fc4c703a227f433681cf12ae057c2a1845f0faa0bfc1268083050629c45f18849174605a453d859f17f10ab60e789ad007a2e3c0ec8baa851b1cc41eb83e305be17942ec828d16d60ab427b8c170d6a2d2c01f88c50f0a28e40828c231723129c6144a39983e073c24188d1935602b453848c783a21dd23c2c28d07ae0f8c16f8731055a305c35a8b4b007e00f45cc88c50bb2179427b8b6b118e140c61184c30f0a30a2463c28d0e621ad45a5803f17be0ab460b8b6b185a0a3c653848b184603ac2828b888eeb394c5e246b5851a03f45b542ad96d6010407e8b4a851b0f5c1f182df0e620a3435a82ad0eea20b60808b38855b1dd415681cf008200f4416883917222ecc0ec828f133920b62ec85e5008213dc15688d08f0b073c4d681d90f0a129c2818a710fa7120c5dc4785807e28e485c80eb020a21145c24775804a2cc4020803f16c623145ad866d051e202c3c387830fa6209c7a98b670a062d9424186830d3d1ad607e828d0b17162c0788b528b17042c2848b66891b1e1c7b78754851b1234149848d0e620a3422a8784851b1dd459883d707c60b7c398828d0d6a1a841728b431fb620b42c58fb1178d1dd639883d707c60b7c24686b50eea1e1614788388eeb0f8c1ee828d0e6200fc2ec85e50d42123417285df0bc60a3c5ad8fdb105a162c08286c500421a1c3ba8dcc8d6b17940e785d916da2d341568041007a13dc60c8b9b098e42c2246c28d0e62009424688c710720aac3378eeb0f021e142c587ad0d6a2d340208c188d6b20e433782ab05ca0f8c1ee86a10d8a1ad43438bc7008242f43ba8c08978f0f8c1ee8b31168a04143ba8b46918f0f5c1f182df05ca0f7418b85e50bb2115427b88c7178e1a848578b31020a3f6c5a3882d0eea162c7d88b44a15f00fc5ad8101174d2f1e5a6803f17c1) (ReplayFast.packedGroup 6 0x177c2ec86431eae024a5fdc4a7173614525f6c8c7000e00fc2ef85d9012630045f6901f1eae09ec3218bfa9803231c01d803f000e300404981d503a2407c0728c03093a127c7908477180f2f7c0f94c0383a20754072812f0126300c2538d028c8707440e7864298071dd40e885df03aa03942f28d070a39300604988c7000e00ec097833b118e00f401f816507ae177c1ee85d907c20ef41dd83790dde09cc1d48f570dfa16d43ba4bed807a00fc60047758eea2fb2600c3d707c23c4c006800f21460ef25fdcbc5174d2fbe1eb85d90d8219cc38a4bdf850a2fb25e2c2851751231e4638b6b01152e460338d02971308fc35a4b6b8bca177c77346b5a1721ad45f14b4b8bca177c773812e918f024c04584a700d62fb43ba80a705122fe23bac28517b9029e1659062805f1dd40178c2317222dac60f8059118e305c0538bdf00721dd423f8291169602140cd81cf03a23b1c5e24b4b96d6307c3418059118e2d2c60b4b6b8eea00bc6018c2296972fec3a340a7980200fc5a58007008a029c5b588c7182e039c5f78b8897232e445a54c03893630a2600cc07185e1d2e33d874a97f73bbc24248c78eea00bc61184a118511dd63ba88c717f62e24039806718012fee5fd8c17005e308c5e38b6b01d22f12600cc1f09122d2a3bac775182e2fee463848f169630a46f88c0697df00bc61181d503a214240728505185a0c0460f868117de120c0328bfb05160a145a5803f17bd1dd63ba8b4b1802023a3bac1d503a63abc5ef844d1802008c11f8bef050a1a143ba80a7005e308c02b8c031712141460f848917f5300e3ba80e716d530063ba8b6b03aa074c7578bdf005e308c0208b4b1806307c2828c0098070a443ba8b6b014e1a0c244805917f630060738b8897f707540e880e505ca0c042368dd517dd2dd633c8b868eeb00bc61181d1178e305c5ba803b1696123c3ba4b75805e308c5fd8c1f0a0630b4340844f178e305c33481d3039e075405f8b69004614141528bef047a2e245ef805d05da00e41428b7497f707445fd8774978f011c5e34bfb805e308c24484831696305c01d8bc789ca3c8a5cac3e307ae073c0ea80c1018a011416d4485890a11b25b3c043017d13be2ae86f0805f17942ef851f005e14542778b6716d6011c5e3849903aa074c226806d0046193c234848d08fa02342d08c2896d3074c0ea823f00f2008a277c51f0bb21794277802f17122d9c5b58f23007603cc5a54481908e1462017c02f17be2d9c5b5851f0bca17640ea81d116d22fec24082a5180201cc5ca80e5182e13bc1728305060200e43388f23185a2fbc01d868916960a0c02b8b7596ea3baa600c51f16d22fec5cd8067178f2d2c0848bc4973717942ef81d503a203941828512972b2d9c5b58047089a2da45fd802f17be074c0ea81d100e60394011830117de0a1445f4b69805e2d9c5b5851f07c60f5c18e82db090317940e785d903aa031405f804709dd00be5b38b6b0a3e17940e985d903aa01140178eaf090100be017851f0bca177c28a8b6716d601140e781d516d22fec16480be96d3019c0858b4a890313bc791402f89022e545f78b6716d6011428f85e5039e17640ea806d00e62d2c5c4802f182e13bc06382c917f60a1c411402f80e62e240368b4b09022e545f78b6716d6147c1f183dd005e0b245fd831105ce0a1c5208497185112065b4848100da121c60f448196ce2dac022823d03a607547578023089e305c2408c1e972b147c2f285df1dca2e52017c0450bca073c2ec81d5018e00bc2774b9596ce2dac022823d0a3e17940e985df03aa008c227851516ce2dac0ea80450a3e17940e9823d0046113c5b8c5df108a144a5b3cb6701fe2d2a5aac30100e2211c5aa4b6989222d2a5b3c0ed1712147c2f285d9014a13d42ef806716be029c1828301185a2fbc289844f16ce305c4458bdf0d12122c142855a9117074c0ea888a96cf01b402088590932193c2334b65872a09da5b1c61503f92d7e0ea81d100ce03925aec66705161a7a5aac5e50bbe23a42894a5b94961cac52d499d855201b404981bd0fa523a603c8f2091931f1c219487790ee2eaa457c5df0bb218fa2c5cb45090e2db45a388c5169112fe25f87be87270e4c097858b16be03ec0748b3f00ce2df22c5c107020203d4598806716a50e4e0978bab16b203ac07e8b7700ce2ce2097c0a70b160e4c154812e909300e433888c91f291f4e609848318390aa633a804109462122097c393025e0f8c1eb83dd0fa608f411f82d9217222bc47482a9133a42dc2848312933b08fc5ae83dd214e2d4c17388b291d3073c434823d01562d6a3e9c58b025e23a401f87d3133a04045ad49eb8b0a2f724cec58b11d20f5c1f1803f05b22d9c3e9899d007a04bc4f582a916a927ae3e98b6707ae0f8c2c588e9007e0b641c9812f039e07445b88b6313d60224729848316ca141407a8b5293d7024c2538b68933b073c0e889eb041e26725b8c2a917351f4e5b383d707c6162c474803f05b20e4c0978b7116b22ecc1548bc1094e28dc3e9850501d62dda5b8c03f174d2d9e2c588e9007e04bc1478b5b174e040409748e98b1604bc0e981cf03aa0744011864d11820a3c144808b065a23a45b38873041e226a5b3c48d07ae0f747388d4704be09bc85c48e9891a2e9c5d48baf04be0eb4137489f8fa6)))) (q (q (q (ReplayFast.packedGroup 6 0x113c07d8b69008e30345f9866581e214145c040fb872600a43ba805301f600bc0e981d50cca3abc1f18021184a2fdc5f5866b0d6519964358bf301e22e021f1c6750cc903ee017869b000e3c8a029c77500520e4c0178053000e01cc35a885880a71dd4014886700a619a43ba8029010e0f8c1ee83130faa2f8c5fb8bfd17f2126c28280fb14811f5643580f116f61f54359c05702dd014e3ba8029089e0e4c5b480430d6603c40298b970a0a2dca359cbf70a0a2df40778baa80a7219c2278b69008a1a5c03c8669010e00bc0e780f10faa210c340882710523a0474587831ede1acc43b8085018a014c152850510160082433c50f0a0621665fb80f11709210e7f587d480a7014c51c8b848fab17942ef85d90bc627e45c5477580520e4c3ba87d5008e210a359c6b3026e093a421c087005e073c08580f317e62df42878bfd0d0239b44138e8b0f06216442180c48fc31b6433147d58eea0e4c3ea802f039e075408580bf108639fc42c47d59e460e4a3bac029072600bc0e781d5004a00b401582ff09da1ccc063849705ae2f7217fc48117ad00a61c9807b005e07443ba87e105fe0094016802b00521f5428f886709da21ca433c1cf03aa031c16b8bd7171a19d4399846b0abe12c23eac07b010e00bc0e781d50d36031c16b800317ae23145ee42ff80f6021c01781cf03aa219c08580c10d6a02fc43b82a505ae1f5417f800290ef12f424a869a90e712b45c74867805e001c43b8867097a21cc745849502161a6a43bc045000e021c15288730f06202c0838ba690e721cc3ec81071fe62ee2439c1d503a2016402b805317d22e0c18680e490cf073c06247e18fc22fd242cc4bd09ce13b45fb8ee117e5210e043802f054a0b5c4058bd28fc3016401781cf03aa1f84012802d018213b45f947e1810e00bc0e781d50fc2030435a80bf097a13b45fb82a505ae2fcc7708bd30faa0bfe17f880a8fc31a0c04381cf008a2f4c3f0804717e626b43418f8c8eeb0e4c017877517ea2ff402c88430bca177c35a85129087021c4d68fae8fc3031415288428eeb021c01781cf02161dd402c86830fc2309427386b5018a009402282a517c2210e4058ef108d91f863418087005e073c3f0869b1e4603140128047008a0a945eb866b21751f863418059010e3cf47f54775810e00bc0e78c211836139c35a8bc7018a00940228c09054a2f647f58eab10151a6e27384ed181912563348ef2851b1254146448d891e2fca07dc2ed16f9021e01780fb091a021c1c98b3f09020a3c59d448d85260a445e983930903011434d40fb805e120433b82cb01f642b40748c2a8903120424642a980e20aa2246c08701d22d22240c0e905222f7207dcc0501d3021c07480fb091a2d54240448d90ce2d02240c5e501d2123405380070bbe1202246c0fb010e2d0443b80fb81d2021c42c85e50bbe03ec5aa84810bbe179477180fa8873073c0ea877481f721cc24640e9810e03a459c80e901f619dc1658baf215a2f2207dc0e905222e9a074c0e90fc210e400380710d6a03ea21cc7e1108610e243bc29117a903ee07780fb16a51f86074887305960cf442c87e090e70a2c1488bd090cf0a2c5f24859859619dc1eb85d9215a1c52074c08701d22cf41428b41167619dc16590ad169d03a621c80871086001c03886b5166603a45984843893617942ef82a9108e1472246cb3d050a2cea21cc1d10d3a394a154c1d503a20c04072408788720aa4043848d0fc20cec19e830105a22dfc0748b608fc30f741eb843c891b10e4457808709191f4e0d5808a8eeb0b4405f44398552021c21c806717e203d45bf469b8cee0b5c12e4439825e00ec3f081d303aa10e45c4802288730aa41ee808707ae10e42c2c1cf03a21dd2246cbd5050a2f92154cbaf010f177c2f181d10b0a06f40d88087055208fc34d88590b2a123440f87d31ca62f32246c23f0d36074c0e781d503a20224246802304de0ebc5e687758eea226c11388668eeb083c10d88728d6b139c79142a9810e0aa4227888b0b0a06f43ba4643839e074443d820f11450aa604381d303aa190c42182a91d5e2e6c35a4843810e16140de8643108621dc0ea81d101ca0f8c1ee84a90a120c4c457877490ef07440478e5300821f4a321c0870b0a06f432180890eea029c3f0812e8c87161442181b10bbe178c0de8593010e074c0ea81d11ca61f4c1548eaf180d021e2c281d1010e01ac42186431ca5210e43b8bc5115e2e9a321c585010e019c036899d1a0516163218585108601ac0348ba105122e8a421c5850c8604bc01d848d0fc21ad44218b9f051e2e8a3f0c2d70fc1161632181d303a222bc2c28b9f00d206440c78399072a20445e88b5b118e00844f5856f0bca177c2ec85e31b9a164424380651d663b4c5eb48c78bbe178c049849d094e16422c2c5850c8601ac03482851741161632185e50bbe178c4638ba517da0e642c2859117f6024a2c2c643118e2e945f683950b0a2f7a5f6c5df0bc60a145d0869b0b36165424f8092974b074c2ef85e303a2063c1428ba10d363f3c2cd48c783a607440c8828517421a6c5d248af807e029a321c643118e00ec5f686a3008230042f285d909e22d645d98bbd115e130c2ef83dd0e4a2c74601c72916412fb64638bed0bca01042ec803b0c8630042788bee9803024c2538bc08c87) (ReplayFast.packedGroup 6 0x1ace25a852b0a311a6e1f4832b08650f0e2318607078518ee2f9909488db17d423640e38852038c10545898d26162423e458b880240d22c1c5f90c7515d62ba81fa822b07f47df81148acb184c0b481fa89eb18a4216872289d305ec212839e891b12d429584f488eb14ac31f445d88ba1462237c6bf1d8111b605681e088bb3cec039851288732a8c1938af087c710b46eb4389881210ca1c3c04505ae09821b7c4db09d2179a156c389078e0e1a154c1231c1509a633b82d504b908ae0258564823700e4338845c812f17fc25a8ea880c3160c38140538cea2ffa017c0651f5d009602980250c8e00bc04b806116da138c5a48b87169d018601280970006014c5a280610cfe046c3ec846c823700943288647005e3a2c3c1822b07c61b0204bc053004a17942ef85130d1a2d42030c06500be2cf41548b3280b73a2c24a4053804a1a4c5a84025804a2d34029847f00c22d0c4168b6d088a14145a48b330f122cdc1568b3b046a00e45a78b4104d2016c3408087005e073c0ea800700f235d459e8b3505da046c135878d0f061cd41f180971662139c06342ad969e00bc00182cb0cee42b45a0406180a611fc5a78061168e121c5a28b491ee209a623e858316a101860178b4f09c619d45c38b4880a700940298b4f169a1a045a38061010e09a45a1855b1cda2cc44138e8b0f060dbc1568b3a86df073c0ea836f008a2cd40638037097a3b82156c669005e19cc04380391dc21174156824e84d32d240438269149d0186001808700c200ba134c5e50bbe125c2894053804a2d343408003010e00bc029806185960f8c45a8b3a80a700945a6802f00a63a2c1158b4900c21f7c4148b4f04d21a040438b871cda2d0a030cb49005e00945a6826900a63a2c11586c10cb21a042ef83dd03a21c945a08b511f861bfc3808b370ade160c1cb806108de2d12115c4e30919014e5a488270d02021c017869f1cda19ac5a18839118900965a8822b00a6009424b8b48804b014c11584751686162c5a3847f005e1a8c00180250d0a211c59e40258cd2000c043802f0ab61a7c598882705a23a2c5f784bd092a009421c45ad9eca09aa2c5c50300a512365a184bd09ce12540198b3087c7000c043802f054a0b442464053968a08ac23f8053167a33445a2868308fe00bc35180870fb21f7c3c1882907c6115434f866b169e2d0459d88390e9512361658b31167600c440543e38006021c0178b43095a14a45f782a505961a6a029c22b08fe2d1402988411681014e001808705ca0c0c0298b3c84570f8c01786a316de140c1158b6c87c700bc351826907c6241c48187e1169d0f8e01786a3105a08ac5a485831cce3dc45a74269805e19cc5a7422b889a0f5c2ec858b001a058a001c00304d208ac5a4430d83a6075445d88b7004508ae4398087005e074c0e781d5061a11fc246812f0d6a3c8c05f8867097a13b415283e30b5a08fc011844f10ee08aa2d6c87303aa073c246812f017e0a940178f2309da12f4433830d08fe021c0e885ad1e7621ac3ea45ad891a04bc439802f10ce0c3423f8f2309da0f8c0ea81cf017e0a9425e86b5010e08ae3ba822b0d651236186847f10e609a401785df0bc601b4035806700d2164c1c9848d1e46219c27685ad03e50c3618683928b5b07540e780bf054a3c8c25e802f10ce021c1f1822b10850c36439830d011d08ae338822a861b21cc01786b516d50186030806317d109a6134830d00da127c439808e84d30c342278003010e00bc0e783930b5a11fc24d8497168e2d0c1348b69004a011459d8b4f0ce6208c4138feb169a1a8c78786d916a1208e74587831dc2199425e82a5018909a624b8b430cd22cfc23f8b3d0d0a208c7368b33104a39142878073167a1a1423f8b3f03a607445a6816f05d201841348471166e0df40cc45ad8b5a000c1c9802f0e662cfc186882d1672141407a8b328b5b000c5b7430d800600bc0e885ad061a0e4c3998b6d13410c362d6802f03a221cc42c888b025e1ccc44d8e531756226c0978087005e219c186489b9162306c2418c0c91172e4442cc873091a00ba2d6c5ad094a129c439885890ef17945b84873800e00ec097485990e62162433c1cf03aa219a439c02f039e07545a5886785ae02fa42ccb4b08fe021c2f285df07c63bfc186484398122f9c6f08b80861b073c0ea80c1097a02fc15285e50bbe17642f181d1061a19a41158dcd00421a0c7d688250d663cec78b8b990a250c362f285df03a230245eb86830cd61a7c41287751e2e3cec5f3830d0a251f5617287d50cd608ac604805317cd1f562f285df0bb2178c6e68bd100a70194029422b807208aa1f1cbd317e600e41f145ad8006021c01781cf03a20e4c5a287d5095a19d402384ed08d616b47f08b388fab1a0c001839308fe12845a18669005e139c04381cf0d6a031402282a516763ce43324775981a03e45c046b3804203e45bc469b9676199601c86711dd5123635a839287c7021c01781cf03aa030405f84bd054a0b5c5e9867104573bcc73f8eea843f08ac10f893085ff084c49a40fb8bbe0f7439240538d16393a001c07b005e0e4c001847f0e661234244848f105a19946044029869e417a001c39300f6021c01781cf03aa00a43ba8053004a00b4015869b05fe031c1f182d70005014e3ba802910ce0e4c014877500a6)) (q (ReplayFast.packedGroup 6 0x11bc827871306d63cb263ac36d03dd307e1fd835b183d31b6636828518e92b7e56f87d099a304d472e4adf940a0eac20f8c2b15be41b45c58cf295bf30ac776836b1b1928164a68a048e1f0fec237870e940b296456f8a049747279409a8b24940b02541fd8a0508791c3e0e786092116413c35c82d10e1e0d840f74a059746106c5028791205641b45a08f5d059632be6069070994f1a4436a4ba387f63cfc5d14c978c4a1c9439186c70de9311636690a2985f0fec37686bd0e252e8e5d183fb1f8a2ba25d1ca5906fa2ac45c58265174530b605681dc98570c945584be380fa059c69e8be318bd308661087789853037c75f447388e6145a4abc3fb1022255a613c483192d255e4ab808a984b0d0c1cf4c2380fe069a610c763034d2d0e0348b42983f0b0c1f2406f9d9a01bc71f4c1d87f6055405b81e69837022c408803d03cd30666b88cf305da362a60bc0df0405304e6228caf01fe344a606c5d30bae1472604cc45187203b46404c07864a2962602c069031d300601d808c952b099457447658ea21d9250ac07d18bd28165028a95142a25ac06a807d19ea317c5d0c0671742022a502ca051ae609944af807d02ce317c69e80691d3e2f8a5ffc067011e2e8600480e4940b2e845024bfd9ece35925fdc7af0ed12f8e1fd806917c6022a255c6271d9a12ac71f4be384a62f8a5fcc07100ea339a5fbc68d1f0e1c025fac03b05b12fce04383e497e340ac840872097df002c0ca4b8d862e0c44348806b04dd2b7e20f83fb08792a9600880c087072a941328ade85df0e0c1e682ef01962e341054bed82ca3b325f5c6151da12fa6420902b0f2209dc8368be780ea31c25f2ce310b252f8e01e837097c31bec3934bdf8f321dea5eec16503f52e5e1f583e913612e0e1ec834516c3037c71f4b2787fe11ba58fc74903b529465ee89e48b93187c40f41538e56054a255c17501bd054e18c815286ff11c425543779c7203541bf85c903f9054e0a98e8f165d05ee0438b59134602b4528415386ee2c7c59783ad06860ffc45b817b1562054c5958a2d0eee2cc20bdc42703a205ec06483e507c61aac5cb4b1f86ee2cbc4f283ad068622dc1ff846f07d62c7c5588b2b145a2c745988f9908d92c7e1d6834302f613a406489a1908a0f8a1bbcb6116663b5c4d08376950f397c0b149a196c22c7c1ff846f16662f723b5c7d717061a5418943779d1e2bac4f38a87164e10241f584330ed618ea0a9c7950ea60ffc59e8a8513ca277c05589a10dde054c1bb4b1f9d1e279a51cc3eb163e28e45eb4bdd87d62ba458e840917af1d242364b6197ae2d1c5b089e507d61d2476b89df950a18ec59249a18c0a18044ef43778e320ddc35789a095c72aa41328ae297af27941fd8b4716c211bc5eb4bd9815a38ba5ebc3eb08661f1c3a9846d1639277e1f589df08da18ec53e4bd587d611b25e9c1b51d992f4614f83e49793145c7e7831a86ff072c71c879d06fe1ee258bc615162d0b8e0bc82e2978f019c0474b8b97162ac239fc73f0ef51d063a0879a81bf037c7a540e1882a07f206dc0e101b5035e06e80d69773094c0a783768173055405c4ba59a1e41b46f34b3181aa10545984ba399ea41b46b94ba184ca35ca5cfc7990edd2e6679d80071e6d2e5e06c82a2972318a47254b8f8c4a1c925c6c16505592e2e06a8a2c97130f7c1ea837281af035c01146e5868e1b925c3c923124e198a1bfc2ef06fe07da37ac6f90de92e160a2802297070c4c5bd8316970300841428d7696ff33c41428cee96fb0c9c1958a6096c3102c5b04b7b80e209ba5bcc1ed1c5a010c79b4b73852200825b8ca9b14960c946798b6f94962a6c56b906d16db09941928d7096d733bc148828518862d046784b699db233046c280ed19e52d862048a9496bb03fc6604b5b868e0f9258bc0d503f9277e4ef846d162d2d5632586470e0926b64d68378909f11444274b3b87f62cea5a9ce3b08652d3e1fd835b1bb52d36023846a969700640ca4b47865a0c9c5214b458c4a1c7a5a1c06707c52d060358276967f027c1514b3d86562a1259dc2db06b60f9259bc629085a1c9a59ac6cf0cc52cce1968a588deb1bd433141478c06051a598c61303f92ace36484b6948310941f24a3988161024559845b15d527e60228e8882b30ff40ac49eb82da184c0fd49ad87be0b824d0c245056d26761fe8e2c926b187c28c4931815e4282481c4151da920b63f0882c90471814411402f890e00ba34bc68516b904ee34b813a918f121c7d748c58d063eb22adc48b0ab502d600480b4878719e41e148bb8c16396a242c059090922de213906a916b089485241f98c2607e23aac403201d1ab61f79002804f009c3aa403180621ab22c0c1271ed90736023858080bb0174732411f839a047a458c3f10fa91ace30c86b28b0718642c1448d8bf2123244dc0391d61222e1fc906882b3180c0ac48778bf640da439c2891ce521ae20f8dde8d0f1a1c17586a10d891f260e787c890cf0fdc0f540e38c4e038a1c3c677070d0aa61b082a8845719e41154859889e2da2421c3f91e05207e03c881e90730134698482d8c52032427a8e4b0d1a1c12411c4e309aa3c2c38b47e1883e42623e1c7c305651f562fa90aa8f1317d43a490aa8eeb18742d5863c8e6b1d7439982d88d6b07b484480c2828f38b40f68099028d) (ReplayFast.packedGroup 6 0x39ac0628605063609bc32383610e32139c5e4436182f60b741ff8319083a0ec45e88345068e0f7c73586ef06c202fc0088f4d063609bc323809d018a2f2453e85290c3e023c2d8819903812f465e88374966b19d425746c98d922cd25f7cce717de030a687c51d08e214c2681c6a50a39281654289e5015628125b3c00702b90dd65b3837499cf004400380c2940b279450a8b25140a04d44c44cd9803a003c05f4cbf8c2a10640fd4caf87fe1bbc300871896c710645b14bc99e9a02fc5e4801d031131b641e842918da10fa06ec42901b913de2ff84f70bc215b2636c3050191304e1958d7e81bb306c06e806904052f962118b9787e62bd61d5843c95af0b741f98f6294fb2b5c18d4a5185ba10748374a15931201f452c493b88e21b4630f8be48d972cf422cc45914d919ee32c86510e0911661948a4a870340b41c041898d961b44331418583120614011437794b20ca454242dd8cf619fc1ff817b0cf62bd41bb83ab06662eac1d683431276109c1f284591982276430282dd0e321adc59f82a319e6002400880e70116317216ec17b0cf62bd41bb83ab06660eb437782dd142a2e5c2058a51086511660bd867b15ea0ddc1d5833307fe0d0c5d5893b084e0f9422c80c4927705ec33d837707560ccc1d6893a94a31f1c3a989df93be27921bbc67b06ee29441dd4a3b8bfe3ab24ffcc5b050a31621bbc17b066e0ddc2108fe486ef05ec1bb833906ee294449dc17b0cf62bd433f893b12b303144ec8cc0927719fc1ff86050e2a15d416e43778cf60ec41ff817b15ea3b5c33f8a1506ee27fc4ac893b01560cdc66049ff942a0ddc19b89fe93b327644d880ad14f927fe21f8c5d1982107c4ff80d5174233ca1bbca3b066e10fc62e841f06ee256204fc09f1a3d24ee49d807d134528ee408803b002202fa4acc95900fa28ea528c17b02a60ccc5284c099812304c07380f319b12aa630481cf209e2d1c35180c894c3181476086b7168d276605589d8942b26d4530895f14862aa403e81350c763f7c50a4be39686023205cc60707fa02e25c2c53f0bcd2e0e30483fd039e107c83c90891cd605145b0c6271cbe2d8254dcb6b0ef102d60ac83fd039e181c6e087c9016a2e144ce437586ea388c1b8477d8c3e117233dc77d02f60ce454d8d7e86eb0dc433d837496fb189c5c14a418686290254dcb7d17c62a6a622c1a5025a41e23bec09502f60cda1e7c77d079d2f8e193832314d92ebe5cf82b8974701f40d44b718c46082a5b7c41f20dd116622c8ec096db15d457f4b6b8ec6069259dc5f3026a1532177c26505dd2bae3138e4a86ef28bc51689e5052e0c8c1f883770ed2277a1bbce3906ee2c5c5754b33973e0aca517c415082e28ba4ffc9ff0156266257ccc5f051635ca57acaf506460c9451d4af594860ca45304a158352257a4abc7551afd15d63958b2e88b718a472f435d899e172c2a442758a6a184c2ba42518d8e31120bdc35d04ea094450a89570d5e1afc168833b02f6116c52d83ba95bf0a0c65f4a1587f641e41b68a1492af09d41ae83fb12ae2e8c1dd845b0bb21c5a552cfdf035125ce2f98b3a92af0d7419d82508e1f3cec0038f2484a309445d1827506ba1c3c35780031ee922f65998afe8e1f094414c8ba304ea0d7438784230775094613a82510cff41e41b6908a84a309d41ae8ba307762b7c12886bf12e619fc35c86bd17560fec38a872b12ae109c7af8e6b183e0e5c37a8eed117925ce525897313962bd403e80ad18ba33043c2c81100762a9233fc2510d7e0d7456f8bab174609d437783bb05ba1cac4ab87cd0b7716d46c342dd92e62be44e5425187f61c4c1ae8adf04ea2e8c6c483fb054a0d3c1b6836b1a4a0b6c6af82dd006a090414e866f04a21e047778ce70dde003c01d90a318ba19fc6c385bb0b6a11fc2b784770f0a360a57cc36d0dde349409a8af895af3f3c28e4a5195ae292c54d8b6f16e22db406a8277143205e60bc8ebe93cf31b414582911b791a56238859284eb0fec237869517c609d45d7845b063a279c1688e7914a1279e34a8be304ea2ebc18e89e71cae2dac1fd907906c228525b5cbe30d2a2ebc22d8275063a29424f3c42b209e279a50ac6091cf20b4438c427597c63a441ae8be317462ebc22d8ad7142a25cc50c8b6b02ce34f40348e9e81b7036c13a4be38d2a0d7419d4ba98be60fac59dc13503bd28e61428d7293cf0f741fd846f0e56255e51c89e684eb028c368802304ea0c6a34acb3b0d2a2e8c4ab835d142a2ccc6bf4a15949628544b949578532255c033806b06212e8e1ae8a5b82a62bfa34acb3b06ba0f64214842b08461a545b58d7f065a296a5b5c35d149625cc56b8be314311a5659d842308560f641ae83fb02a60c6452589cb0d2a158c1b98af5015a330c16b87128d2b1ba46bf8d990e021a541448d7282ff05fc7a34b4789ea0324314868d150d2cee1ae8d7f15bf2d1c525832515352816592898913ca17cc0d48fdf03b90d7680f835c8e1f0fec59d82db0bb20dac38c435d94b228141d58adf086a0d74836827700ea080c38782cb17162daa387ca0507560d74836902b0f2232ba1aeca0507620eac56f843515622ba41328ba907f63b5c3878d0305820f944c4835d1746348a681ced70e260db46918cf197462622677c3fb0c12422c827836d06be3f8c0f74ce787f6))) (q (q (ReplayFast.packedGroup 6 0xfe4184843e8aeb049c25545679496089c4d144f794da089c4d844ab8dc20d32184c30901b5104e1a083778822290a184ce8f066d036e06d8b2e83c70fbc0f140db81b62db20f1c5f31fe9037619b8d7281b70fe438480db09ee3f1457484130aea0ec452c80dd1a26407c58e8ab105ba09940f1908b209e219c3aa86730de2427c36c82791bd5078e57483b115a20d0452c8ab120361ec43a98265124e248c1fc8ef513ca074420f87e10956189c0e483ef0bea02b4381800b000e2f4c39b81e304ee0a5409c8cd507ca2c940238e0b061218042b340dd95a2296406d83f909ee3f145748a8506ee03741a98771209e41e473c86af025a415a3b8ca8507da036c1fc84f71f8a2ba41a08ef513ca1f84055870319a603143b88ec08aeb0fe47e28ae9012a10f418e841f083a3bd45168ab1209e1d5473c831903961abc54280a515a20a5c1f683411c4913de1fc8f311312107c110843d087e279433f831d209e1d5483c8e7915a21abc542812d014a0d4c1f687a289d313a4113821b133113a64e5820f143111be3138bec882f253c11089a2879f26d4110895e87172704110896a81b72cbc0a980db15a10d563aa8d7285df107c75040db8aea036a137c1ef101e0b6208ac417162d043e4da82651381036e06d8a5915fe0bbc1aa83cf209e422c339860901b60fd42378a5902a6043c433907912ae351c80f909f036e203c13c89e6821f35cc0e780db07ea249c4918153142a09bc20d843b021e0a641f286dd07163592087ca2d0c2a106458e8ab117162c5c08a877b0ea2043c05284c303de203c11582d918fe3c1c68843cf8eaa036a177c0db07ea27941f7846f163a11b43b48e3905de3ccc5168419145a036c58b901f15610bbe4f283ef01b60fd42378b1d08da1da43d7879d1c72296418e83311562105c58b8a2d0c4e107c1e78e4b05de2ba21e7cb1d0bea296a1aad01f18550d4e52c824715090cfe7f390511eb620e47ee84f6856b41ec21e40dd9fce414438940db82a60d4c568904f0d5e2db452c8377150a0fb412380db15d20d041aa87a90f320adc0528e7881b72a14123815321163f9c82783f708360cfc7e2841b150a091c1f68927124619cc35781531fce18241fb81cf06ee262450a80dd145a10641e782b7056a0294057829503de2c741f286b706920d2c5c38fa502ae036a1e7ca2d150a1e4c3cb8e390f4e15941ac8b2b026e34f459240dd87ee037462c433f87ee073c1bb8337079e35cc19f8b8b07ca33fc3538b3e879f0cdc6b983ce86a7054c53e8ad116da0ddc2748ae9068229644f28a8507de02ac1238353164a180483887718d5e0adc822835489d329644f28a8507de02ac12384e9163a1f543b7876d0f321e9c3e144e994b22a1412389e501560fbc493892307f210743028ec10d6e1c5435782b70f261e5c3cd8e390f4e1dc41ac835503c2277c099833f078e16f4767898904e60ebc274839f17ba28b21a9c3ef02720d4c31d4a7d96da0fe419b83770e12054c4f28ad1150a2ac420b8a7d1e6628b26edc2d10671375e3018ea882f3037c0bc80229bab1a4c77b4dcd8a42045a6c6c1371cb90d762f8835c9b171ddc6c4c29707da1cda6b9c3f71e6535960c4831284df2b445168ae9131209bc1a0841902ce40ba69ecea9012e343e25c86c0926b187c6878934945f002400c8160879f1c240a98a8515622e2c5688a2d07da0a5c5178b6303960f3a5b0d079211205823e4c627039e39ac30387c9096a398c5b04d3988060f924ecc3ef13b2077a691c01b002a0392393c4270c4a348c3638726968f10b40e88e6b0e2e1ae45a34d3188422f82693c40f1fed348e31286630dea1b3439346e38df63dfa2b1c6e30a7e0d321f0c4030d7e0f842b145558ba61552661ccc31b2a04146bf4d1f8032002c0604d13880611ba678c5090405276609c89d8999b057c09a8d26980f00ec0604be187ea10fa5e8c169034904c606483051079047e098811e95a71cac5694bc9884e2f8234dc7c70d3529f6055829714fa1ddc58b8b2e96d71b6484f870095af18043784a7d87e207243a987950e6e076c1a8c351056514ee5b5876c8a730c1419c43098a7614e41a6409f8612027a52dc989142a0bde0998aa50d590bce17b83c905e5294609c835683bf0fbc2f9813903bd27ae20889ea86a71db43d38352948705b43098385205a07ea502c0110545276673e83568b63002c009808a87c30b7c16d8375808a3e4216ecc071856290a0bdc01b001a03020a9c1530cfe0b720a9c15302f60b741d583ad0d960cf41f0860507fe0dd438a43e182a60b740bd83ab067a1b2c4ac43759dae0db46788d2485bb05ec1bb8ad7067a35fa0dfc3ff0cfe10f20a9c2dd1d220b740a981be86c303cc62e426f93122fac59741bf9d1e2db20a9c26f02a605ec73c83ff0e2a18144ec8ccc82a709bc0bd81531cf206fa137cad70cfe05ec1ff80c50c0a1c540bd8153037f1bbc5024153863206fc5288153139605ec53680ab0d960cf466041bf94b60c641ff817b076206fc0ea83e106e906fe16e841d07620ffc18c817b018a18145e8834506c209bc003814f0076071c0df8fd903310d860bd82dd07fe0c6420e83b117a20d1c73580c50c0a33641b087190d7606221b0c17b19b20b74376818884df0c640bd80bf00223d3416e83ff083a0ec45e8834707be) (ReplayFast.packedGroup 6 0x1e261f8878894fb122c64941e187e20782515c3d107450d160a083448c1b1834307860b145503de08480f7189929b664f80ef1a39272e206856480eb01d47a140e181aa03824d8cc0901e203ac07c8c3c8b27187c2c941058216041461947b18bb61ec23cdc79b1362310c07e8caa936b13b44da436186c2272c621810b19ed29866428483190d248e491846494bf191c23e4a5b87fe1c6200cc0190016030a525c4c719910576092815c945b08f45164a438c121c62520c3f31e3528fe62e828b1ae128e62478e14946b074452044f38afe0b242794a3387d60782516c24105b5286650c8c930906326250cc489091e383a50ac5ed0bd62bca4f6c6af00050d1629f834492af18245bc4923809a255a479cc3b18fa041464442ad87fe428c38c410391e60ab47748103021a30e2479c92311e5279633b8fb2868b0d147c249df8082119a4e5c36101e203e463249c1947235824c9c009000e039217fc625166e10b42c78ecc846338742448c9c843f087c17f821f128208944c9421f8462087a17fc21905fd26ee33a8462936b19d45a649b181e203ac61a49ad80da26a601f808e934705440fd436199e60d846c249a1815e02ac4ca4999807e2f1a4b5c3431eed257e4af8285052231da4afcc6f051636fa4abc3fb008e012c4d649239246332407e8c64924704140858c3487bf0f7c1ea837891e736145ae8c5c917b11f4329854090ff02b44d4487b8f522102175c2eb05ce35ea420c841064a0c8c51a484194be0ca451f4839864e0cb44f647b5881e406a3d8c5e10a391ea61958327065a28ca3d1c60b0ae1197e0088b4a83ff184c0b681fe8c4f10b431344438c02189422187110e2e3b3c1e886cd0e4915d61dc843c86130c7c1844567a116410c82743838d5e413a184c29705e1021e2ec907d010d0bce3008ecf0e290b7609980db82d22a6c2b240a98152036c18482dd02a60c6479740db85ba036c179842708560c241da833b117a2e2c1c18ba485e702a420282f2879f086c50642f381b602a40e78e6b0c4a1c9439186c70d9a13da16ec30901b6108416e815320de3cc216ec0db1d1e0f3c3128ecb0d860c2416e8ab117162964516838315d22b4420a82f306821ed480d43cf81b61f347478309079e0ebc79883090acd13de0e784f68acf28545588a2d165626245988169184107ae0f586f089ef18245434417884242321e7c0db01520e761fb90688737043c1f2438f8a621d5a1c5c019069234fa1c1cab1152a2962184c0a901b605d621681cf080a39ac5544131816e05240f3412787320eda087c39b0ae902a606d83090152043c76184e9019218a4216883d1d9a392c6808175024e09fc0988567117a037c1c184f7076a094c4f3438381b602a408784e9085a0c24761812704fe04c42b388bd0c52392c27a80c90d1a426438286d9107a3b340ba80df17720e72156cee9187a040464041318152043c27480db02620cea13fc87b044e23ba093c87f044e23ca087c0a91dea036c054830907ea108421e901f087e0c7427a80c90c5220f476686c3019605941cc812704fe41bc087427f87160f3c13282f30f6a0ab2087c0db061202a409384f507ea108421e86291d9a0e64064868d03a239ac41e843f04fe407c2ba83b9059a0f943f0882d17a613dc0ba81ad05360af475c865f02f21424287804f09620e3c1c1810f15a10e3e0848b72870731e40818c36821f043c5898081071e2b8c2308383015a148461e438f82723142093c3f5084210f4314843f12be105a054c30901b6054c52c8127071e22f42018e8f0c4a35fc0548427076902a63918841015235c434a828b007e3172054ceed1abe02a41488c5c8f37330462e80e719e50e7620184f501920e746f382850516371463e803f0d2b3e4412f86770e250e76346842d0c521e6c422839d041513de0d88ecc871f049c1848d3101b50d3601f808a824f036c3d183090f620af416484f706620fd406d842114b2054c1c783b9211a036c21081531072255c49183e50dc20d34005825f0c8e036c31281530dc20d3438281270a7e1ea42d386948f53004c005808f0f522e2c62149578842256431284ab1d960f942848b5916be2ef407f8b38907310840e88fbb10590e3e18487b1057a13dc1fa80db08420ebc41c83e5071e423241cc309066229640e8883916722e84491cb8b16ed1ec627b830906620fd406d842114b2054c68987b117e20ee43128ecb0e46257c49189590a121c3c2558b8112ae1abc1608bf292bf10843918ecb0d1a0fd40e88ecd0fc220b475c86e11dbe1c4a4acc019002603924abc2e11e0e27fc07f8adf19791f5672f8ef68f63036c210908d14b20c2419884f70f6221043ea892397162dfa3eac4f706120cc452c8841075e1ec45d087d4907301f44c447d5942a27fa3d8c0db0842054c27a80c90c5209fc41e8ecd0732143c28483b917a606c44ff84b10f53020458944f781b613dc3d1427f84fe26823d1ce8f06751b2e31285031d9513de06d830906a70fd4834430981b60c2436583531d8613a427b883d03a213d40648629085a027c3468e4b21321e8c2b387050c961b841f283ff076a096c3d482471b891ea64dd822715791e8e09883388f3710b45bd8f0c86a70c2419e81530d9625643028ad106a6357c3b8cfe720a21c42313c1d11cd62982184c0db0842)) (q (ReplayFast.packedGroup 6 0x9d2682c5450ff21de267fc6cd0d8e198a1cac39516810b5616182d507c90b3e16783f906791fbe24385270fde3fca67cc0990086003a0f6ce3f07a207b266cc0671fa133562fd861d080a38b47e390891bbe3b3404c800e99a71a3438b86a302c5332e01a869f1d02209c09b8d6296ef067c5bb4cbd8d461a3c3314a6d9b6633ec0798c6a81ef03dc5364c978c2e10da4d1c60f134618ca647c69106060d9c13c4c838e0a25ac37f4719808e26d423586790e31003e0078e408887003c22142ad801e0ab2179c00f05e50616007818482f3003c0bc42e3801e0b8a393c00f0e4d30a60078c288313003c0c446c9801e1b22128c00f04a102d600780b4982f003c60b4b7d801e2df263bc00f192d037e00780de81af003c06b46f5801e1bd20a3c00f028d1cc600787308b17003c2c5418b801e062a0a1c00f0285316e00790a298a3003c81449c5801e3b3a2e0c00f0b81058e00781628cc7003c3314023801e008a2ccc2d11e6d025e020806d093211f42cc809708cd13860da84a116ea3f5c27084d50af925be728896f0442271260cc04108c90e8e68583a304ed2dde015805501092d961808b6494972224447831f111928fe34182d2835700f403481ab011924be32386fe924f049473183d11c59077609a81dc91f3091c15b430d801e19dc398401d947e0a4c1448c5a801f0c34007892f0e560072226c7f90fd1007622688f8801f003c07d801c9227186c38f430d889a0c32483ced70b692366213872485d7032c17548c197a63cfa455c6291d95195620d8654913f0eac75a48859afa36e41768cfa85d70bac60c444d889a249c00790551905213e1d5888a8cb70fc44b9465587563e8a326c4190ac916062c083e4856b0ad404a445188421c82227c1bd0362165a226c00f197a113c228844d0c6e34122c2c4870922323a226c00f109e32f431a844d1cbd144e0dc8e2c88b72d4c4e540e987623cfa00bc4c30982332a007c017001e03a44938c511b8a181422d40e9802e335407445118a3e420a283c52b2105113604388c0801f005c00786251a7d0e46845856120f10c366f08926803b17ec1c8400f81d2221449380170452003c00e830d0a26116c30280c1122602b4664430d802e1b4c3128885124e08a4007801d0a120c3429480c1122602b441e88d919550c36227844d0a62241c302889f1cbd03a600b88ab0da6420c284863708b60e4446c8cd316ed02f66ce8a4b1b5d005e05e801708a2113c07485150c3233e2074c0e9002e144469f8cd8817b005c07480bd1b5903a632a865b0daa03a42e98619124e196c3268c77203e1b0483840e98caa196c36a8017089e114428a830f060a33fc72f85fb124e1f4463b40178caa196c36a88ab0c9a113c00b800f089a141c67c852d0c6e14ac72f83d719fe1c5c0748f9f203e161418644f1826a2b7a186c89f061902f6228844d0c0e02f42784dd58e7e07f263fc33118fd3366228844d19b218142784dad88a211343028d1319b213c2455c8ab197a33e64938c838e5224ba628c523122522ae65e89271906314410e88aa990720f464185091ba931466288cf9120e147c6ea4cf98da636b4284883d11b233e26f0c72f11f13756227844d095122d62f788b49b8b147c289c625089e005c228801d1dfa144a648c48919212a964b98135154936fe201871688b7074422d48b5844a22d26d0c5ef0452204a45ac6331d0a22d20a8c1510c652c5e20a8b169af738e40704d718be639726b2c1df1ac340942a44d5f885a42626aec7eb099929865308489091e38026adc6010ad134fe0e786091cbd34f61a183ab08360e7a68ec37903760dca5a6c225026a2d3268ac165033e082c06581109a2308a43194cff802e003c791812e99ef17ec8134cd5839e17f41c848d99156035446c4cd39156083c4424cbd8c8214b4641cc51120d320620f8e1a98ff1074780466f8bfa18f2155c66f055531e623f808e98a3003c00b847f011e314263bc8f90e5a24ba628c44d089e2862427c619109d313630c85e6984f123c61344c5898a3682621c1831ce90e4630d8e5e86cf0e441b34c398c8e19443604c378c3a18f2077c0ef1093212463380f119f1212608380f5189503be68a8c8301de361a336c4c3109100ce336803294b3296434e8b12971717ec5c54859809a21646ff47d380d21f4a2d6c28b00ae16b224ec49d135930ce02f8ff2974b1a0c736403380662e92616ce870c6530ae117863286d301241b44bf3805a3d4a5f6c669091e3e6a5eec04505923cda5dcc44f1ba92e962638ef29743123c6ad44e9a12613a25c5c3f90e290aae1558eea935301ac4d44b878cf22c920f3c3f703cd16b634285ac93ff27fc148828b1ab92dee09a853b12e520c6113846c8f17187420f8ecc86eb12d4418432f86d60dd2032c06505d23be43c5832e96e7019c0464b69810225fa5b3cf3f012a0fd419b4b5f8a4a148c584427b80d609ea5aec01316cd2d360ee8b4b9d0a18ca597c3f90e252c962fb859d1c792c5e3568f990ac92bfe2968edc888712d431481d10886032427a86bb0d6e1b343ea4af388561c8225bc6b7096d2b8e35d86eb0e312b7e2fa8c2c95673c745b449cb842e272a0ffc41103fd2aa61fb8f3e952b0a8455947758bee1dd245ac3ef116913e614584f8950b17ec83047c387da1f0a3d2c3ed0f49) (ReplayFast.packedGroup 6 0x34604801b085a090200dc015001a39e405480a5181208f444b818f0856006c71a88b306b9006e11e800d1cf20e7c604818f0856376c6918015112e0ba40f58cf2801b003411e80151d1e0902006c00d1a46005411e823f02f607ac4408cab015a02ac330400d910208f400a823f018e003400d818f0e02100c19c80bf198202ac466418f831e0054054423f84fe08cc848423d802a08f460480a90842063a11ec86f07f20054359841d1cd608f432e8642847b1acc396800d003602fc1fc841d1cd608fc11e8ba716b22f144d5472d883a0cc44f646b3802a02a443788a710de235c32e8d231b8603543bb8753110242740bd8cab015a19864878d1311991976114821d10c5195e0568892873f413c0bd435d91ea229c46b832711250906054872d11e907ae72188a6831f1ca4495401f87de11b200ac39f0482302400a842b114500561cf8241080a005438088a2802b07ac42e81eb0482302432b8427073e413c32e84050bf6007c00a818f1a4610bc1ae88a711ae059c721832719d633a41db8ddb18e9197684582408caf228c1cf464f8b462bfa0f5c241080a07ac845439f873e23d41208405181217ec32e8657003621bc20e84210eaa348c36a86b30d690e7e120908b0bf6003400f88f51ff602542ac900c83d7193c330908503d50dc65ec8bd4818f003400d831d018e0ba469a80c0848318642fd864f003e1984121823d0c7a18fc12085a50b5615041cf884b196207442f384ff0412392438a81af036a0dc4378484b873e17ec30c863d048216ac327863f0a5a08fc00680150cc208f45c5886f0de2023c1d8895f10d2083c444439f8bf6186431e82410b4a195c330884b036606f41cf87051b31212e11e823f1095090630c85fb0c7e14b4120823d047e003400a808d109727fc45f4241909621bc72540c7848208f418e80c705d2230e20182d8818f090411e83f905b2031a437c1d110dd228e395892a912f230c44b82331145230e10e821b11dd22ce291890e9127370c06a873e91230fec1b8488f8a6a34fa446c32108651c060e8870090a705b413a485182ca15ca426c16716f51cb6396892a8e3b02ac0ed4701885a39aa0f4c60903d10ba672888f4818f031c210892b0cc2031c210841b0cae1c04448888d083a107c203823f002a007c04a83b1031e223c525861510a222cc42681671a9e0b9c174871c90a308fc11e885110a6059c6a682811a9d214611f831f04ca21440b38d4e911f224c11f8deb1aa20994447816710a5224e444884d02ce3542448c0c708362382446c0c7083a106c20f88c3111a2244449888f111208fc11e831f04ca091c6de48c38cc2031c210841b0cae1c04461841d002a006c20f80e501aa345c19188cc9187031c20e80150036107c07288c311a6106c20e84210cae198411e87011a1a091c4594d0d9a1a372c07a8d6e9b87183c10e80e0825f16a457f40c7801a090400a824300360fe460483e5000604bc3578ec1018d28b61448dc293db090412183f5145a27b41f24d358d7e100c516486f883e0fe473544758bf211d242acc8b034634d2425c86f10962152437c22d044221ba425c227109532c66588e4f112d394619588cc9c9f089c4314e4b914e083c4404e4381aa235a6e2c61302d237120bdc00d003602fc689817a9963086c107886e90d308fc11e895f10d130260e784051cd50e7e32b823f0cc2090c1cf83a5084e1bfa4d8c3231c851bde37a8ebc862f1bdc700430d88460a6418b81cf08020f941a4834b061a02cc05b8022820b30244d88105189203f46584311862e1cc41884e0b8022001c0604de7883e1874037878b10d607441fc88430fa210f40b885809a0b05b42088e4c95d310a46ef44b7854212da1acc35d15d20d643d2c72f15b1139e2148dfe86bb0d6456c835d0e562bb21aecd630bfa0d6456c88e10e562bb430d8175080a413c50b8d65043610ac54b8e79072218fc57284e706ba2b844b685f11a091e5e28f8f6086b30d6433f80950eaa0fdc15a4359a11618241fb87a515d238b4154812d1f92029482786af039e2ae43cb843f07ca0b3418e829514d20fb41ac47978f2e025420e8a970c120fdc3d28ae91c5a04b447085c115da38fc50b8de7202625b26f3c2151c161de43b186190c7e14b40d4807f15b51e5e20e8a97209e1e945748fc9157218241fb8e2d025a0294357831d0eaa29a41f6829706b30ae43cb87a706b229223d2ce3f142e087473c80a520f204b4307904f0d5e0fdc3948aed0842408421f81bf1bce29a418e8ab90f4a1dda723ccd30e4511d630c84749c7f3a4420f83f7087e0d5419b4e2f87ee17f47e38e2f1c59051e71f806f028d39063948aec9c7b1bdc37986629c5f1e2c67c886a9c4f02ac5d7909c8f93107c3e44e2588e2164a186c299062239a418682d89c471424064435d842e0d743b0877713962b9c2d18adb1c46270c1f5807f1549388e83c812d00fe06a21aec2170ea61f9c3d08ba91386420c73c9079209e147c05284e7025a1abc1ae8ae09c37186c21087229c17085408a4e018c421c7a6ffc61d1bbe003c7664de781c237967478a969bc317ec31e4dc5842e103454dca9b03f5341630d863d0b4a16bc5738adb0a6a2cc422b8d049b5f0ffc38a4dad88e214526b2c61b0bf61c8c66987249ac717f481b4d3f8be604e46b24d0b82d2))))) (q (q (q (ReplayFast.packedGroup 6 0x3662014c02b1b4619a40288c6b005a015c7458495097a2fb42a187830cca093c1528028810b0dac1c3405f852212046b7405780a231ac0158da30fb220cc02f8d8f012e0a2c14886991b3235f46b78085179a23a409d82e506060b1c1b18db920a21b14350800480ab015c02a88971af9025e02f8d8f104e00ac6d1804d1cd902162428daa80bf209c0158da300a231ac1498feb01e236e467d850f174a36aa028cdb51be2366201acd6f1b3211046dd402f99fa36e2015c02b00be31aa015c02f1b6600ac6be80f319f601c4028810b1b1d00be0428034805700d403d802f1ade00ac042c4a11b6900ae6d9802b14d900be017867d06d23662028c02f00962f3402882911b323e846b7405180a2211c6dc405180a236ac6da8059006a00bc2af84a11b66231c07f8667199e26d40024051806a125c6da4035805e378c6dd402f9b3200bc6c78035009b1a0c0428daa806b36d40178d8f179a01446be819718d600d46b7804d0cfa3e844fc8071199e039c67d40359b6a01446be802f1b1e065c635866b0522025c66781cd108e36e41038035092e12846d58db300b2231a103cdb5032e31ac2488db309ca2dd46dd4035805e363c0288d7d1b6a065c63581cd108e36e41488097199e1ccc00286a10cd634bc01a823511720b4c41387831042093c36b8dbb069e19e427741cd9b6a01c467d80f31b6612847b88dba832f010425281bd06f5025e0178d8f00a235f46da8d2f1b763de46358097040e2ddc0738d4519f62fe45b240979a5e025c248875b1b661e0c0e6409788fe12246d58fed1f9e207c7dc8d4480a336ec0cb8047199e025c6b7828500a2017c6358db51a5e2f3410380ff16ee36cc2708d44840f19ac415419780be31ac6da8197199e36ec33c855d08d2128407f8db2832f025c6b7805f18d636ec6da86790aba11ac2728db3005603cc67d4051812e35bc6da805102de31aa028c47f050a098c02b8489092236ac6d98051008e140c66781cd0f0239140cb826a839b36d41268dbb00a60012028cdb5179a0a3400281cd054a0ac4667805109ca191c6f98ce709b2155c048847c839b0a14697803504c6202c3c08e4504d6140c0cbc505110905be23f8df0812f01343a58dba810b1a143408d7d1b7201e4423402f805e017e6da8f791b75017604b8c6a805f31ac0178d6f021603f46d98ccf1c5236d2017c05f19f634bc01a828f010a00bc002805d104e1e0c4a5880b199e0a9402384ed1e6d025e0858db280bb31ac147805d02de36aa02ecc6b051e065c2878096805f31ac02e8d7d051e00d41558783104e05bc6d5819705a61a040174197892214146d9416f891228fa042c05d1afa0a3c02080850f06209c0b78dab0d060b4c23f8bc682df2f3424c85c90a3636ea042c28f1296202c1558ccf054a00142768f6a80bf017c6b7866b051e02140788c6b0932128c6d58db30e5a3e044624097986236e2042c05f1ade02140788c6a810b01746be80411e09017e33e804d179a03c4635808500d621640cb8dab0d22017c6dc89a908fe3fcc07587db199e20d42408687000902160788c6b0cfa032c6be82e710e61e3c3ef80851b561cb46d984a300a203ac66740859afa0a2433e831d179a025c3478315148900be4228db8805705bc6678047005631ac0338c7900ce011c14286850cd61a7c4128f17113636aa015c16f199e01746c78099039a001402382850d0a19ac0658bcb179a2f3c02b802b09221a5c2d68d99104e209441482e50f0639147b7880b049e0bec04282a5055e0a9c1a0840f1e6e1eec39b84f909ba13ac3d987c7005e39342198dab02ca05ac03982071b6a10d424b809115dd05be0b780ff18d505be0338f83094a36d202ec2811b4605bc635805d1b56010444f428185021e346d942818d1633ec02e8dab114e1a2c67d816f18d60a04344848b0cda35b466748a78a1e36e23c6c68b19f601742828daa8d1701746d5816f18d601b40758ccf007603e46e88db282df1e346d1867100ae01746d5848f02de042c3458db88f1b015c02e8dab05021a143c68ef910e636e4451c50f19f51e36015878d1c8a1e0c453894b055611fc667873300091a2e2818db280bb228c345828108fe1224243848318d636cc6d188b30082023c4a580670f0233ec722805c9167333c451847f0912120c6358da31b6a00ec272808f1c16339c6f986030802157c71648a78cd63e3a451c66b0d160a04656489f80da226e24c808e912f3fb46a2445f9b76117c6cc46b18982122c33486b11ea6226c01b880f9ade34bc4078dba8d631a843e787ad0d61222683c908b0ac221da440c405148521be1d7870290d3002c0038194830718840c148538822214a0eec5f303b9218e09c8d708dc7122c613418383061b8a1cfc60f073d04be2fb812e8fa700f43e9485d8b3a325a425cc0919a920c61118ba88faf106c44f472d890e30ca380c60515c51ace1f588308cc30d644e1438987820e2232fc3f915090e2e0e9838a84df1004137465d8cbe2fba321c9bb124513ce16584f2896f073c677439f843a240a1aec403168d090e1218b7c85d3109c63b427f8c42350425b8e3c8483188471e8722847f1ca452e423d8c4207ae1fc8421018d063e2928a4e82f714dc2cf8e24818f391c76540bf8fae1b4c25b86f480370c8c44940158b5e1902006c015047a) (q (ReplayFast.packedGroup 6 0x724180878b02ca13e448b85ab1bcd13e6384861105cd11fe20d8af4889b17c4265844d0a8d0c0627384c50b4a1674222847509f2152c28d890b10ae124c3f187a108fe17ec43a83011e11146e2a584f909ce13142d2859d088a146c42d84930fc61f9c2a688791f92029426686af108515362228449015a17d4265451b89f2146a2a5c4f908ea13142ce844311fa23fc28dc5f109ce111422584491086132635784c889f311d422189050a42244223fc5f308fd13de1618b750e21139e0fa88f689c7112c22485f31ed2196a1b4c5210c2a17d41b444c58c2e37821b4c445089611240e480ad06d10b9e225844705cd07d623a81f512210bfe41e850f05fd118681190828057185c0154085896a3aa429b81d503a602140c0847b20390216042802308c215a2174c16d13d63b242b94211812e39220fac21103ea21da131c4010fba02cc71680b704c50846395892c83eb1cac49690830a3e139c44185f509c6247c222844b088e112410888e300d6233c05884cb0fca1fb440087730aee15c4519816503ea3e2445442118886139c44185f509c6247c174885f0b56246c26288a90422214a174c91f0812066c111816b05d216dc76b88da89271114223807f092513be22284471c21139e27385ab09c6217c48f8363115213ae216884a89cf110c27185b7210a075c48f84c511b61014454830d0436104c33044e38b3a169422184450896111c482885f123601fc2f88521092615143d087e286fb1c6c1be849889c31194231800714bd13667c98546899313242268544898b131441e44c7827e05e2262ce2321050f761ee83d704b5126e215825a89331c0c014449586860eb445b42e785ce200c2b9448590021fd42a24481a04a25ca23fc4450896151222fc8030f42151a221c52d072911062fd863e872b17ec7b043878b5218f21bdc40504b50da63e084ca86c7184c4e587790e7a0c2a1adc5f91d350c36213825a8617112c22381690ae50c0e83c8301825a0bca17dc3ab18490be61f98f1485e7152c2df854c851f0a3c51642e98d5a2fec72642e78892112c3de42e38a5620fa169c5bf0b7a15c2017c6b700a9005e0178016830b18740c28ecc858f17ec16187170e220f441ff86790e0e38aa161c4e31375014601c8050855f073c49385e6855b0fdc3e442ab880a255a153c42107f2181400642a387b239ba149c6190a561fda148c291052624dc09c8978852704cc09b89d2852326e44b281351585031e3518d02801b003406341eb801a07aa11ec00d04790906006824084ff003413f40bf801a02fa146c00d19f10a2600686f68503003465e4279801a33fa135c00d1c7909a60068cd284c70034273425d801a37fa12dc00d1ac90966006830c828f00340a34251801a38ba007c00d001d09360068442846b00341564207801a1f520e6c00d05e5065e00684f6831700345dc4185801a06120bcc00d02f1062600682e282df00343934163801a30a20a1c00d031104f600686c88277003412840b5801a02d208dc00d182d03ae00682e881bf003406f40d7801a035a073c00d0de9029e0068a86812f00340c54085801a050a03cc00d18b501ae0068c5080c700342c5405f801a203202ec00d1389016600685c080af00340b14055801a198a011c00d0045014608d86711ad501367d48714806f174c76640358aa616da019c61d210d00c61ff86f0802f005c662402f817a005c262402d8b5e2bfa015c5370b3a1652014cd990056368c014848f18d605bc6da40299b3200a40158031006e12b46d980351b1e368c635802d005e0134019882710523a2c7b7849517e6396425e8005199e01445364037805200dc24d8db4806f00ac6d1803118d600bc6d58059027900d60158da3006231ac01988251dde03c467d80350a1214146dc8dab0d02121201ac03100b900ce6da802f0056368c7f58db9006231ac01486690d3e1a0c6d5849b1b6603cc4514031805200c43418032806300d401780290056368c334869f1cf6209425e8eef006236cc260855b000a333c6da849f1b561cb467d8d6d1ed60b5c6b740358056368c01b8039101d00ce6d5849f1b6900c601a8028805f00bc0028033006231aa01ac4a71b6900ce0198d7d179a0a4c1488d8f1b3201546b74031805e00140198d7d005200ac6d1806b006a35bc1478d8f1b3236d424f84a7037a36ac6d98811199e00c407687cb19f63bbc1808ff3072a018c6a24035805e00140198d7d179a22bc2408677007e27946c78ccf04be09a41618d99183e0d9c0758b41061633ea019c28b050a0a246358d6f115e363a017c02f1b1e0a4c1478032805f00bc6be828b050a00ce01a8c6a805f00a40158da3005e35bc1488c6b1b6a341c2538db90d6236ca017cd990056368c3348bcd005e211c6dc8fa1008a333c01984c70f9e1eb47de82a508bd00be0158da3179a0044003807100f233ec6d58d991f3a015c16482bd199e323c017803280af3e7412c825d06b6191c32482f904f20a8c1b340558cee0b2c053825b0012001c1b1835b04fa0be432882a306ce09da028c02b1b4619a402a8bdd0b322e846b78043199634ba014c02b1b4601446358dbb00ae3a2c01480050066333c52782911b320cbc6b740299b7600a4667802b1b460144635802d00ae3a2c24a8e79015a2752014c05118d6017c0148d6f010a) (ReplayFast.packedGroup 6 0x19e446d83cb0272089431780d71726222c42f81bb1829078e324864705ce0fe40e683010c6218b405f81c903c61114394892d123610841e588db00f241bc6178b2f10be233c33a84e309de3dec60a444785ce24441fc86050d761c5a173c2e70601110e05f83010bde112c2238c2d0f450f2e05f844b1a7d0f0e29e86e4872b1c9407d83d1014e179c1c2c6a50e2d02162d085ff01090e0e202838507860e0c0f443858096378c3ff8880817f0c0439480be870726d444040bf817e0c021b1c6fb06162f2205fc0bf11060d8c496860307090d8e39780bf110611142258449072a23ec48e83690bd622b41b185450396183c3fa83830f7d0e5605f88830c120e1611e82e6870718240e78445088e39e483c8bc3176a2eec2af809109ba125c5ed43698c46320420f8e7920f20a3476643638c1208f41b1822f10c10d8e304823d0fc20874456430b8a16166a05fc0bf12420c2c39788ec8617220c0d7c60902c5051629f8187028a352a0d0c621054d02fe05f888282c718940f540bf817e06841c1816320960d8a0b1c1e3121a06bc0b188f0835f182422284491e121d641e580a50ff61fac185416383c62434222838520f205240a6813f03ea0da40e58c11114a06bc0b14369827e05240f1836912520e5430988a501be20f21cac80103c61114225844708921efc2b9816502c60e545da43858c12111422487e50fea0f2c1c2830a8797078c222844b025a05342a38918870702fc0d0838320f2182c222844b088e04b40a4814d027e0d8c0fa890b0a8e1fd4400857302ca1114225844902c622740e5821d176a1efa1c1c4450896111c22485230bda39e405284cb07061f921cac21b11490e160f180a5015e07bc20088ca86c7078c1b189190be224321c1c8010f450d8e2f585ed12150c2e1c184d085d3112c22382e8834302fc0f180a90c160684173c72f11ed0686827844510ce41e473c9023025a13b40d082e701ae246a173cbb50c62303a0d0cbb10c62302a06bc445089611242f584d8817f217c05f816901ae21940b5886d084a11ba06bc0bf02d605a418080d70e5e059444c88df084a3a8206bc16502d222a420f82031d9a174c7848759008635cc20f83f7039e413c1aa8171066e0f9409180d6817f068418080bf045e0b9a181c38907090b9e223844b0c1615cc4048767188902fe05f887905ce1cbc43842e790ca1ca4443862905a718040f542ad8c520a9a05fc4470896182c2b988090ece1dfc0e58363043207ec4f58cbf07960b9c2f485ed017e221c438822b10e902fe10c8cbf017e23ac48e890b0457189415340bf843207ec20a8cbf125a086411588df11aa239c2028701017d08ae784812d0349051e314842d080a051a0d0c1e3088621f40d08543080a07d473c89b51d8107d620286090e3207a4025822b08d619d444041a183c6110c43e8445088e06840fa8e0f192601b42028c1a83eb15bc2a1830a8343078c0fa8443114a21f416981a10be224342a1856f03c60c0c11682ad11e10c0e0f184450b6a367a0d0c6110a8615bc1ca8303088a112c22381a10346117c2b943958c221c24222844b06d20b9c3fa839488871ca41694395833e151a185c1e30b690c0e0f18445088e2efc5db830317610b4e0fa82d311050c0e24b85b28603078c49242f382ca3e22169c2d3125a17ac30584450896111c845904f02ea19cc2a287f5100215cc0b580eb11290b4e0f1892902ea22920fac1e3089611240e5861302d20c2c40188090e7a1e843bf81f503f60f2c2e885eb015107d60f1844504320c0c43e41e383c60b4c1ca84e703ea0bcc44385fd1f923c24052812d0b82111422584490899078e2a582d303c6184c1798301088605a4430444389ce0b4c0f182f30c260c040b6907511c90c060fa85f3088a112c22384850ae50bce02c84e683c722a4169839509ce07d420f830105e611d4837891511ba02b42a68fe903c50c06273886b03ea111c3c581650c3a17cc22184450896134c17f857710061e842a38509072a07d42a18443088a111c31f8da51c1a17e40ec8df319c10bce1808de709cd0b4e169854b03ea17cc0e4851a85a711d4169854b0c220bcc43a85fd09250bce169854b0c22139c0fa8445089615c40e582f30fca1fa440087f90b3217f48248f088b33139c225844710ca21443c542f3872a139c222844905e515c6169854b072a139c222844906d21f94179c4cb014a3f2444142d38a96139c0fa8445088e17a42f8847510ea3c2409682f30fea200416943958a3e0e52249c4e703ea111422584471e1204b42a387f5100215c21b4c44b08921c2430887be83eb07d447b83690b3216b402c88870bee0c0422284931dba16ac4308b8b1bce3b5c2b0855d115a237410681331a51124e24988610b56405a249c51f09261f8c3f3854d0b8311d448a44938886242428f84928b5b0da402c891c8b330da418084430b32247481985b71ac516662fe900d0bfa3d842fe8f090abe15840e78445088e18d470884fb0aa5162e31a85fd1e12073c26984fd0aa50da61b4891b0ab70e4480b436991060da423a89108aaf106410685648a970c0448f44f988362e5a1b4c1c90bea146c1b48301039217d42a5851b122e17dc30e84f90c79152e18081f511da146e384844b088e1124308880486d31c24180844312020da445044f98bea))) (q (q (ReplayFast.packedGroup 6 0x3b340c380de88971ca4225428f851e37241428de88c8b0f6c21f402180420a146f646439902131a317c1d30e7518b607783608c23382c60042778f2241b4815827721022f9a0a8c60f02a2370a2f8c6a90da9162e4ac899302c10b7e16f867705b1158e2b183e48aef169c712450b868204cc1ab44c79a26131c39785ff00bb100c30082e70e2a1ae402e83178d9a0c5a263c0ef0e5e152c50a84c70bfe3a3c61785f1143618442e944c78e5e03bc2bb85ff0f9a131c55f8afb139a146c56c44c78a7a1f3430f81cf0802182484585e7213e029c700850b0b36131c2c585451d39184630781508aef1cbc2a580ef0bfe032441e85090aed17fe3948b028ae315c4845904f062e1ae403c45f1819213d437982788ba72a746e18a1a81770fec05d45d188c619e432145c984d638022e0c327065a29122d9c72916510e1629189da846b181411a413d827a09fa053c385014d14f620185d50a7a1c5411987168aef357c0c685768b5b010471945998a160242124c1d3170907be1e882d8829310040118249029207ba2cac3b71b2d162e2008e2c898f06040bb84c68aef0edc6ca43638c420d8a2b8c609080204ec366888100aa09a41e1454b8a462bda263c2491cf1125e29b859288a31b8c6488e0c812f02cc04b444b8a4a148c58543d98a7a165204bc0b7012d0d2601e81e885fb1ec42c941b7830206da124c0b3049108ce35e86f082630d2469c40ef826203bc0f3c229043a266a0dbc177004503be09880ef0c563cc2077c23308023f140f388670632182483c8e7920421c543aa813f01662dac04a8023037606dc0d6859700e603ba119c1310466087450d413185fa0da40988179846608bc4ba413185fa04c484c83d9213605f406c8179098e41fa17ec2fd1e56357c11982290e52273a17ec7e1045208bc49e42b58e5224fa091c32509d902f6016901f001a048c68980bd0a95048e277802d083e07441fc84f501921a340918299092e2532091c4f501921a34016841f03a20fe40918b91105a04ac75386e105573b7c5974123801a278c1ae86010c56344c22585b502460aac18e8a57130e2c6c591807d015a04d408b876503510aae06484f5005a107c2258095073202f46788dfa824718ac1ae86010b6a00b400689e309ea0324346841f03a2344c1fc87050db21b8459783e505820b1458d80ad017a336a006d08b005a1824838800d10ce395409182ab08ea417a155c02d001a4044091d08b0c1241c433988671caa1bc436c907907f23f141548759039e02a4091841d087e013417e845109dd048e69d83e5084213ba006d08920f218240168759039e0fe42b89071211619cc15a867f0772106c21f8337001a02a415590230c820e446e785591f8235d484f81230db209f41d442ab8c12073c15586b50d82026c3518fb4801b13bc2b8802d07f20ad433f83b9083618240064571805a0fe43aa843f012a106c33f83b88a8b004c003816089df1ca4596444b88962caa006c3f90c4a0032031d08b20be413a016c063005a2bf410d8a28805b018c2bb85450ae213bc0ba8e79080a18740e885fb08ea0aac35a801919ce392404e883b0bce412c0168541117a3e1c3d8457180c615c42bbcafd044e278a2b8c06315fa08b422289868a0f408c320406395fa018c2a285070ae115ce0998b1e878f18ec4ec8753078e2322031cafd00c63a3c2b844ef8852212a031cafd0a8a13bc58d8aaf0816018c4f183eb17ad018e03185718e562cb2031d08b209e10140ba830d14522b9c06a8303130e0c6403145198d4a146225cc01308f9018e444905f10ee422483c908b00c61d5400985591afd0d4625c805c84971e541f3840b052e0d446c44249816e008a05fc249049602fa222d0790292111473c454d8dbe04a42a040558d7a1ae402a454b955e278c58d84ed14511516054853f8e5e2bf20c5cb550cf6062a28dc34113b102f605e8aae89df2abc1938afc89db0874291865689cf17f4098840100c638b400884c68263100409840bf89a202fa271c0e109bb3e6484e44d989b202bc05689ae89b329ec05589d683cf052405b81e6860710340b381f70ef238e43d987c50605098e2fe8262817f02fc32244d1817e1ce2237c0ad041e11ba1bac54f06e902f61928a56802f005c05e44c9852e0c8c15c44979e923a52249c07f1b99121639f8b6288df0354089874d0e9e38e43f3900101c1117e1fe8184889b2d6c641444b8a462c6a224c1671345111e21681d107f222ac416809f1f7613d20c4cffb0bfa073c30d84d31c363f546b184fd0b16416c2f340758caa01d43eb41858bfa3f1c7168043084a061404c8dde825710843e84037983a3954832814b0baa02cc0c4803707b204ac0bc44458166131a221c40304b50c0618e905285d3187420f83f91bce23046f041e38c42078a173c6210a6e180438887170dd6078e1e883d704821aa439241398806344c23189bb0cf21c4a06bc67908c502fe18080bf045204e418081e301ae0b9c21082e9055a1b1c120891f1222182c291844285d322a4173842103c6035c17483cb8d8e0902174c91f0602183c17480d701d6238a0f1c2e720aa04e649687290601035e324864705ce0fe40e681e3017e0c042f7844508961124223891b01ae132459740d78c92191c17383f9039a0c0448d8729125a02fc0e4844500f2) (ReplayFast.packedGroup 6 0x17c2f880110b4e11c4606851d05fa08fc25d818102ee0524013401180be131c010809507ea10fc20d8be9002e419c077862b047e14c4008828680bf131c01083f5087e106c20f8095002e419c1dc823f0cfe009a01fc1031e7601cc03240278e5227a45188b2102462ad2010c4c707ea03bc0108027031e019c01f87e10b4e3c1c07281d500be365a01fc4c70042009c033808b132603bc00b818f069a06348369055047e17c45c084a71af20a146b440278042131c01f87e1002e41541fa80ef047e3f14836802715f100fe01084c7002e41541fa80ef007e08fc013843d15f2106c8364027810e264c1fa8435010a009c4ff4085969e1a5201fc021098e005c82a83f501de107c0c68187087a41b41dc82530539009e836830706cd008600b862b126a12ec2f08021004e00fc2988089036e15da01fc4c707ea009c00b80211f8a09dc3f0905501de145c2388085135a028a013c021098e005c31589350bc2187c1fa80930b6211c428b84a70b2616446408c0508360e6421e4021898e005c315893520aa0fd407785e50bae08fc38b82c105963d744ff836704ed005e00b84c707ea009c01087e1132600fc0338f071e76023416f904104bd00fe00b80210a1e142401f81ad098e005c013802107ea351c6808509019906b626380271a6103360778b5f050e08fa046cedb1e760b62013c0170a1e142426383f500421f844c98027031e019c7838b9b00be169c30f84a906a63d047c3846b0a6e05ec621859080bf0ebc1d88435036206b2013c0170042143c28480ef007e2d7c6ca84c7002e14242878021007e2d7c3f089590336211430f80ef075e0ec421a8c651aee017c39184ab004d00fe2d384b0804f14247498c65177a35dc24482cd05163c5c6648747004d008601f8017098e2114287850901de023403d809300ce022c1a6899300822aa4254859f019a08fc2f88020819b1f340688c2f019a148c1c2898315922c641f78aa4819b0084138408d802e21142878509011a00fc1a984c6807f005c422850f0a1203bc01f808d00ce0d342f880a3970208fa046c0ef011a12c4256859f1b6e0a72046c0ef16be31946bb805f851608fa01fc4c70f9a034461783b8802f131c1fa8017007e351c02f4011836206f449d801080bf017c01f8017098e3e1c73a8257011a140c2278094811b131c1fa8095089e11c4008403f802e131c1fa9009014603343c2808d0126129c2818017098e02541dc8281007e09546e980d117ee165a140c017098e0fd432282d8819b005c26380cd04af095c00b84c707ea025414082d7065e1c4a140c017098e09dc698823f13ce0c94137c7291569095e00b80ef0f35090639182410b0e2cd2046c0170146095c0468ab284af005c31640d188420f2a046ce0b0c3e301c01d84bb1b5a0232051c05f1f0e3d0400b80ef0146413c16b87311dda08fa066c3f52011028e02f8f871e82187c00b84c707ea422c827860903d20a04137826907b610ec25b8fc1086e1bc202fc0171a62131a027c0d1019a134200bc4c700be0fd4077804f1e823e1c3aa801705920b447058847047e1c5c38986010de20ec44e04017898e013c7c38f4100be005c1fa862b0146095c16587170e26175430086f1068a094c01181b708f615dc1c74257898e013c7a08f8700be005c1fa80ef05c21a8c39882810daa1a3411f89ff089e2702027c61f098e005c21087230d9a1b1c135804f04ae347c3e6842107ea08f461785d91e69095e26383f5057a095c12a8694857b131c1fa86bd05c106b62b18576809f187c027405f81de017c3aa81ad0592382c4088847053b27fc11f41ad898e017c7c3861f07ea03bc0d6841f083610d413b8e75053a0b2c11f871715f217540498bfd08e2166a14ec4c7083609dc21a80ef0537270411f41ad898e017c7c38f4107ea06b4165843d047e021c38b8713169e2b5a0d6c4c700be3d047c3861f002e0fd407782e10d461cc414086d50d1a190c21e823f010e27fc69c8093035a0ee45fe835f0b36175438a41ad871a165c253836280bf1b1c30f84c708421c8c13583f50f9a30bc2ba404f87ea065a00bc4c707ea0f6c14e82c10cae005c36a906f0cc5005e26383db053a195c33282bd05820afc14d86cd20de187c39184c707ea03bc315843d002e013c169853d0aee14c45af8b80809f06c44ff40178c3e131c1fa80ef0c560b4c389853d00be013c2bb8531002e294a027c1b1035a013c0db4657857a0b0414e84c707ea03bc30f86650cae199c36a84790d1a1f5c64087170baa17a43ab859b0a3e2ff44ff89f702a22912333c29d07b630bc120466584ee1f34653465785820a7426383f50cae1b54331c7170e26180484f465787b6131c1fa87cd0ae90e4e4b3893d12da146c4c24271948e2694524851b14a909661988c7f04e20962001c00307261abc5ca46558c023aa2328c5ef169914964d281dd14a9144e29b8d5a850f31946c282871aed13ce01f83b1089e097c3258e768023024c30f8ab30076023c008806900da3d643ab86d10a26301a0c7cbff0fc2024a042c61f01de14945af818f14422a8c0428f5901aa13cc4748b7e8be3148c60145158a6e17c428a808c8be3010401e85688a2b01a4036901c86c7187c32885170a2a38c42cd83630dfa17c2328c4710ead01966c28da51aee01946d841878c3e)) (q (ReplayFast.packedGroup 6 0x32bc37786a706e60b54751421987ce10ca101ce3b07d2102c44641ad8e5e02140d6820302ea0142101c203035a17b402489cd15fa29bc112821e840706b40428049139a2bf4305805106ba180457d8523054106b604281d1083e0fe40d68aa906aa413c84590791cf242243398f370d82080c35383e5071a0aa20d6c22f00920864042834d017a182c31482d30192107c2f681ad13c2148c6158815102e20043d088bb1b1a05940b589bd07c6198442282fa835b02f4305862905a6107c2f68523185602b440b881b10321d4c3a887630a4a2b7c0d681a6843308bc02482190bda13bc16b8181043f182c4588753102e148c3194219817a182c2f685231856205440b87530f420604356834503f23b5c2d941f98e522b520c0c72913d102160428181035e286c0428181035e17b42918151053a2a720c0c08503f2087c50d80490bda273457e82191d1e2a7420a81810aca2afc3bb8ed70ea61e8457d81dd0a6a04d42618546843305a430785ed0c6622d440a8abf1dae0d4a0fcc1f9044a08644cd41f980920cbc0fc85ed1336280451482871f9a0d8c1f8876f0eda1e643fc86251d1e0b4c5038a270a6a04d42a384c1201627da0fcc049065e0a0c0b4860f047a096476b884f03f21ddc3a9828b1162214c540428380920cbc4f18a83116202c41f887690ede1e743cc86251d1e41541698aaf0d86295c5918415052e0c2418f8aa505060aca197c32f1452148c1b1c99b0c1617b431988b5102a205c50787530f423b5c1b1432f8c56222c05e8169047a096476b83ab0b6a064c6a1423d8c4a3a3c16989b7047a278212cc2590ed21db471c87630aca0cbc20a813304eb3a3c548425982d217b435686251d1e0b4c5488acd047b105413a41f99da2159420a8de4810b07e412c8051047a148c02484ef0c1a17b431988151c72012430681130aca3b4420a8aed010a09ba12cc36903f20124277904f211619cc3608659187217b41be863100921bfc01441f986d2012430685ed001a148c028837d045e18cc40a8e39022615940fc8ed1082a032c576825904dd0df6089821902d210644d143698092148c1b4436b826614ea1b4c60d09de044c2f6821902d218cc4d18817077e10643a9846d13d10d9e33d8af286c7266c1a28a2686a7200445d8afa869b18a4216806f1f1220f40e883f91156222c04f8580868b072429a897303ba04d41a2416f9a1205ba165c29f05950d262da8d42868b151c1e284be865f08645e84307a1123c9c83c42fd8e5e2bda0d3c07d034d0be684a8a7e809303bc02487291d1e2c82170c72f13990b7e3978a6e85b7180485482e681df012474880491d1e03bc00b42d992b622c449e42cd84922d82077c22f00923a3c08980491d1e03bc02842a1815a1942077c0490c1e004404285230bda1ca40778aec810b0b5c20e8523059a073c827908b0d5e19cc36082a104aa1ca456a808514b90b5e3948a88859b0fe4394843d13d20eac45a8ad48597108c78a42c98c12413c61c8148853b3a3c02842858e5e286a028c72f0bfd012602480510022090619b812a847b0864089c7291461034683c83f7039e106c12a862f16c10146028822f002d01460288aa701a2188402480510bda08f4169860912c200441428523136e0b2c55540d180a209ba042c0af065224c43a088f880a3012402885e9047a0b22032c72913b90146024801105921f34028823d0c1229fc14b832313062b844ed9095031e1db435787a701a2023412b8ac880a3012416486211d961f3411e82d30c120b34028893d0092004416487cd0c423b2c169823d0c1203141668051064602bc14b829d084203444cd89e10cc2103c032808d137a057c16b40658d8e148c31086af010a01944ea8113022e11c4065807b04820f8a028c323015e0a5c45883f1031e1dbc3578799165e0acc028813b072501464588753102e1db43d3876f0fd61d4405785231262124c61582cb0b8e2b94265825700a10b5e1f68341026e2d5c2e742cd847a182431082d300222a044ad89b30a4602b4165c1350ca207742e28d6085931ca459080110e5201242918281002e2a24164839f13d20da451842c9852e13b4518841f07e2063c6d086af019641c45b8860102ca2dec59442bf82ce2a6a15ec8b101622eba14ec52302a10a2e33088b114d10a1e50088b113350a1605680af134d0a061918a8882a308740a842718a6e14f2130c8551b2d097e0e78dd681a3034482a425787de142a12ac41b05f109362b7837c817b004405e41b780ce20420d8c331148106b60ce8d14832f0874449401b843a006a0c7c3f11c4d061e2f78d108303083458b41798c0209320bbc405032d05261ff80790e2903be208844881cb0c844ad40cd8e522a7a051ced7157d02361ff86ed0e2502263948976810b124c032c5ed0e9e1d443f3881b099e171c319404982f2004439785ff15ee210419c8a6f153a02bc1cf8cc1143605d4062404584c2012402281e880bf00ec1a4403f8c3e19548024027983e0dac38940218eba1cd416d4011898e407c00840178e522632008cd1300be004423884c7004202541fa843f08362fa400b906701de08fc00e84f31dd9004600884c7004202541fa843f08362fa400b906701de063c22583f5087e107c21782a50c5614c4143803e8023187c263802107ea10fc20f801720ce) (ReplayFast.packedGroup 6 0x354357877b063e1e7c0c082f51d06408c36184df0ef9046e0d0804881b3033400780d881bb0a340e240d9944a068408940cd811a003c29f82850c56004416f80cd09d21cbc30784e313990336142904f0c12004416f8051073e0bf435b8317029102e62f785eb13c10236548808d004e4064137408d804e258413781af045608f2044c3a31a79009e3978a9c801f1cbc007802715222dbc54e4027804e003c1378961055a06b455340379d0a4272013c00f0e5e2a34066834d12ba06b454c400f806e0044013800f03a207e421680c909ea1a3403783f5172234c47c48ea7021e0aaa037c72f157d00de013800f0e5e07e41858abe804f003c4b38037004e18a4007872f047a0a9c55f403782ea009e0fc800f801e0224216906f004e1cbc044800f1abe0fec21681d1006e0d3406484f5185e0bf4366813b04f202b42268713068e0b5469d8d1d19c500de01b89cc804f02240078b911abe0ffc1a680c909ea04ec184400f811201bc05c808d107a03642168f8900220fcc0e888690486003c44588ab0276009c1bc40b9811201bc21683f3016b0cdc21f406f81121cbc0378175164e08f44ba406f8c5210b419c887b00de02e405a81751e56031411e8cc1050e25c205ac87b067218ac05a8f2b1dae16ea05ccf8910f60ce421680b91e56361c2c3908c817318a421681d10092051405c84b50c0e046c2f3858d09e90226044872f16de17fa044c281011203745c182b481bb089406e818081131cbc1ff808881bb38d406e4089865e089404443699a260b5a140c28106c7089400b42818e520a021a9c323063d0a061ff8d131d821abc16b8281063d0d46357818e869b0ffc3134345847a05d4112432f8c4e0142190c7fd0c650c7e14b818e842f103410b409f83a210b406484f5107a027c7c44265868209944f5816d0701085e10b845a813f027c1cd431b94fa3272188c1211e2108ee2ec85df047603ea12cc4191a15069609981a504b20a0a185c4471079096612c875e86131b1c3898b550d810bee30482da84ff0e2c502819082df32bc377870101ce05ba125c3ff04d21c5c3988eb4829f218c3a1814e846b1d4c0f081db0b86092a09ec2350d6e1aec09e826b0dd20f0a11ac60514b62a5411a86ed0d9e09fa073c6b70d76039a16dc7150e2e19cc07542c58d7608d210cce6104310b061e08376847709a43914045880a18243d5804483ff40e476481fe829f0fbc52841418282053c01140638c12395482580628473168429b82da83ef168421b4161847208ec3dc40c783ee262416082fb018e21ac0e8878b01a3185c2fd82a8818f3b1c17d8fef05f6031c30b85fd0c7e19bc0c48ffb1f92073c4218b8b0eaa15e4162809501a219fc6ba8e9d16d609c42cd40c78c2e17f431f8ffb1f92010c1fb8b790032058430b866f0bfa073c42182c90af2031a17dc2e905f6156c76342fb8bf618647b08de10a5a16da04dcfc91716210c33985fb07f21ad461c86c10136027432c86a305f5094e129802285b31ccc2ae871085a33e1c2a042c183ee0b444ba8227127a05d416042d183ee251c10d897481cb03944ba425b87fe096a15ec329173e23e2150c18d05d109f61ea829f0d6902c60588b33116107de4c481f704fa407c1508983127a258402c898d10861abc2fd82bd0eee04544a381d10c3a21ac3c582e905533d84154863c857b02b42fd87530fce007c4b38ed71ec2261428f852d099a115c4bf42a989fe15f2150c84304fa3f2416887d10836025480f867f04a23fec7e481cf1716210c33980590bf618647b0866f0a5a0e447e08dcf0b6e162c5b58f870af231c213ecb8b108619cc35785fb0d82196435186a51306256c13e8961052e0a8449e83f106460af213ec059131a256c4c18843171619cc36086a70d46196461c83f90bf61074057827d05b21da43b78e390ea21864748894716c6032c18882a9063a147c296811716d2254213ec27d1f910bee13e82a184a23fec7e481cf0c32179c337855300322e6482e854084fb073c20e843f087a339c5bc827d063507de0fb89750542256c4c18e8f12c20c8420582fb0f1224f217dc61b0bf61014827908b061a30e433986c10d46244c1ca867b0af621da154c7150e2e19cc36086a30a3107de154896112ea260c17d82c1064e102c2fd861b00d6422c0ba8359128e03540fb8e390f8a0e24219903107ce261c2b8896683ef05d44a380d508061c5c35c8673039e2cc40fb898702ca09ac2b8871f007e09c418542fb92ea2584160893d0bea25d420185fb06ba1c5c4a386af064e144423742d38a5a168c1bf42c18e562632154c40309360a864c6872b12e90a2e1a88eba82630a642118130850f02bc05689328313386c30d84d3039e17f40c4866f1faa13f4847423d845e06b417e81eb835a276c02481ad044a08f40f5862909ea22ac34682d303a20fe4210862b0b6a2d5433d87050db21b8459783e50d820a6416082d517e20a3c52941eb8c5207ac2f482d3011a2c6c56486ad0eda1fe46c68b18847b06b44ed8225111606b402485ef050e064c145823d0506350c0d680490c56241c564428b817a288c56e80c509b2059c65b42878bde0eac58d8a25159205a4141c36b0d5909662df8744847b05ac0b48a12811b0ffc51a88ab075613d435586f901ce01e40468677171108960d68c02843f)))) (q (q (q (ReplayFast.packedGroup 6 0xfcc008805e807f00440fc804507ea00fc0088a0f00bf31b40074045807e004450781f906160ab40f58966807f00440fc8e8f0022023401f8d131592148c2f68150807f00440468dc30eee1d4c0fc803f213a06bc4de403f8022299a00bce8f01190046315801100a2004406783631a260b5c11f8247002e01f41a780e5030201140e783f90c0a1c5476086bb045e316402f808b00ce408c01f81f281cb00441fc80cf06c6039411f40cf819e39e4052801101ce0b5c71a901f06aa17c4137823f01de044a073c3f9019e3f140088e411cf2029483c812d209e1abc073841d105e0c0411f40e787da0a940678e79014a413c35783f9002202d4137841f052e0c8c08982b917be370a067c011019e08a40c040cf8022060406783f9002208fc0728c0301ce407c16b40e7803e1db43d3876f0f3202b40cb40e580223b0468986af05ae02ac15e909c819f00440c083f9002209bc0678c03003e1da471c8dc302261f8479f80d390de00a2067c0111d82344c357835305ad02fe43f8a6a817b091c62c409f8c1600da013cbeb02ce3082008c09f002205d4067802d0f9a0b8411480bd01921b0c16f87a5017e0a7401340cf8c16004404f817505c217bc11480cf1a260bf42918b4b003d033e00882df0c16004404f817505c208a4397888f006e2bec0bc854a813f3a3c008809f2116413c3398609039e0a1410e80cf005a02f4142834f0e5e0b7c54e839f007e0bf2067c011050a033c68982fd0a4617b439781511539033e008809f209e0a1410e872f08260b7c2e98a9d15b20e7c3bd80d5082a0bf43cf80e7028a1b0c75e409f9d1e00441708285043a027c01680bd0f9a0ce443d8bad050a072c3978ad905be174c0a78a9c813f0874307809f1a260bf4291801f0ea6205c0c3409f8e5e2a740728a6e80230d3c210812303a213d4064868d1f1220f408783f9111604ac04f83e502e2004475c8b2e817f103c1a083ef03924274055829706461da43b78d270f3a1e642e6870b0e1a051417882b30196033c069823704ce0f8c05f8165023d048e12081232042079a091c2412042090480f8163048202f46898123142e27dc0a0824b0682182c50382430f69048e0b182411a2602f41a78413152e2b8452481230455058e120901f02c6266c12080bd111e084c51341638482344c0e980bd07f2058c10985e904d208ec132831d1a8d09a61c28151136d09964478aab09da2c62120ce8f0481092e2918a24848b0f9c196843284870c843db423d853a019211dc88f130908ae4db89bd134a1984115899a82db0f4c51540a393d61de439e816d0c16396c20980a315f508ae20a82648407080c4f5414f882a053a109c4030c020b6a072c21301c902c61d680b0844b180416c40a78bba029a10fc5f319a107ae0cd834483a7066c0f5405180a22db2098c1d3026101961a7806483c30fac1e340a78bae029a0eac4a109ed07161ca871e81bb03740e34197848e0ca43e1403f896a00fa0a7c3411b1505062f785ed132904f61a0814e8237108444583b1037e3b12072c4dd166103367e689a113f902c61a1817f028202160ea82ca80930d3c04280490162407c06640b181ca02c402440e580920d3c80f8084809303941a7808507fe0d8c024834317ca10ac11d8f97019a0b2411e404981ca0d8c024834f010a046c164856706cd046e11e8e8f002d0396072834f010a18ac1ff8ed71d8218140d086b70292046c0668051027a0a1208dc60507fe1c5476086af069e02140cb831d083a10f40df835f1d1e046c14a83e5010e08fa0cbc0e5069e02143158197019a014414283ff1dae3b0430281a10d6e052409ec13d0d9e16d414481931a8605a40b38ae6835b0fc45d781e08343191c32482c4832f10747f24037806e061a0b7c32b1479046e0c0818f05ad03961a78e91010b0194007808501ca005c21083f31dae2bd44a3896d10a62612077c325032d039604283f308fe003c032856f0326021407281690c563b5c1a440e589f23b5c2b7862b0b6a064c6a180d982d6285a042c085019b1cbc4ba4085810a02c668980b0810b0144007808500ca023406c833502360ffc06680e5047a05bc315811b019a039411e8605084e0ffc2b785b501de2f044b5871701ce1adc13f872082373b5c2b781930c5616d46a1816902da1cbc4b440ef8ade18ac2da85bb1a8605a407240d9801e0a12066c42706860ffc2b7862b0b762eac3008caf12d61a9c59f8cf3005209a407382eb072e087a042c3ff00ca003c0e78609050a422c82786ed0dd20214213896b1a761a9c0f4828906da092a042c56f0c563b5c2da8193010a350a058c1ad05f902160b6835880cb003c06680650162036425e842f010a261a06cd01909dd02c60668065163618140b184ee80cb033400780650162087408d40b1819a0194046801101b212f4077831907620fcc7e2809503020b5c18e829707e202c412282770535046e08980d9897a40640774065819a036408d8065042641bc2108c031b820602032c11b01b2033404680110342071418c80650bde276a032c0650c1e03843bb875305f107160d0801107620e740e287691c72370a0e2c9db0bde0be20d0cdc103420fcc1b48ec1052e0c8c1a8818082370364066808d001e046a0a2c3231ea1046e10e811b00921054307860506d241c414b832301c2) (ReplayFast.packedGroup 6 0x38dc20d83ab0dfa0e841398336808b02d40228a0f018e034455f40c781ca259c063805f1379031e0228a0f016a03944b385fb018e2b3c2d28c36818f02d40228a0f01ca259c8038ab9018e1874113824d00522b54216908310ee3e242d781b317a6163c56282c714c103960638acd008a283c0938acf01ca04c44de83eb0e562dec1798ad48263011450780b5080a05d40c28ad5049a2ae2072c045141e088c4de817501c9049e063842f045a066c0228a0f031a0edc56680b50b2a168c5628127137a0c1c83c8e4919b201fc62f41278336075c66640c781ca031c4b3822d016a0114507842f085a110c7c4883d019213d45338539024e304a063c045141e1dd405a4045826226f410780b5018e2b3c0228fef159905ce29b85fb0c2e0f7417382390bce1a940f1826b039a244c34781f6808b02d42fd80c7159e185c09889bd00562afc1f5840d0be605cc56a87cd157221344b385a50c72147c0bc8a91064e035421988130f8e299c3a98d13008905e601581731d1e2b52063c02b018e2b540b9c72b157d031e309802b157e04c44de80b50c36031c3bb87530d662b246ec8131137a1ddc3a986b3159214ac05a40c781c209d2007c00f018d05c600787ee82c7003c52c4153801e054a0a8c00f1315053e0078988829b003c4be414b801e253a0a2c00f0a4d050e0078b1c8283003c589402b801e2b44015805915a900ae0a08acf0056259c1269075157105060078ad10056033c4b3402b801e050401587790ec61ddc3f38131137a04d4566812d15a2210c3578143159e05a40d38a468287003c568859d1ace160c289851f1592115405684cc8057003c5688131137a04d456685f7025a18640cd8557197e2fac5678165033e2ae42ce853700562c940bd85690dfa14545a4828a828304c44de81410eda1d8c5d18a4682832b7c5648d1314ce04fe1f8871c8263003c56885fd1ec214b4562869d148d04ae19380d5060503460e882e90f16034443541239d9a3ca208fc099180d046e2d1861706b5044e2968f60821f08340ee40ff87d61d2441840f787a205ca077c06d08f903a62fe899c81cf1cac4f440e58e562b52067c6170b4a378205ec4e51be502e60078b3c81470c6c2488a38811b31f46fa80ff19ad022e007845880bf0124028c5fd00464054006402386320124028802307ee10747fd843d037640ea011c0490bfa15bc011805f029a16ac74c8dc70eea190431e85db0ad215ac2728679008e339c00c84670332128c0e0405f8ade008c02f87030092014474890791cf2413c4da83b51c0a00a470485af0372394c2478c8c8047014402484230bfa073c202904b20f24224845904f027e19cc378834b1d6e0a6414f827d0046141c6ba817e80df1cac518405f9d1e0146045908500be0234028818910ce2a3c1288a031ff62e2c83a8b6b151607fc06580b9204601ba028c05f011642140468051151a1cac549408d8146023205cc0290c8206e407b40a38116421423a806e811b02f40518327017215bc045900702ea1c0c83c8339011902e604584e70147028c045908500be15bc05c904b2116427c7e980cf043600a2067c72b142102f6045805f0173421455f40a38116014684280508117028c0458e3f00be02f40ba808b80be033c04580b8819f017c0679073017b02f418c800f15a5033e02f80e5019e02e600780b910ce0c6456540b9817a0c640078ab7141a02e4160809e81cb017c067808b8632003c55b808b1419033e20282fa817b003c18c8abc8173003c1e740b5801e2b42054ce491d9a0f445bc405f80be012405480b1a04600ca054c05f00c7111403140a3801e2ac204fc3270816086c5a98b3080bf017c1a7809f009201443958ab4813f017c395805f0092027c1a780511461027e30984051f8e0294205860901aa0c9c10d87971ba9017e02f808588ea012202fc08500be412c73c9079209e0d3c6ed908b0e3615bc84f8fd3153a2934192808d9bfa06ec6fc405f80be02340518e830c0e3c2409f88670ade073c04f8048814738d41fb842101690236007805f0c0e15bc0e78405011a2c048258fc720f204fc0078b01013f12d430c852b0bce0b4422e408d88c20122045c0d503fd017e02f8085869e0124037d079027e4224845860910ce40342ac903f0cbd01962848b8e80bf01241a78b0300a3412c845904f0ce618240e7861b2106427c67286f102ee1b6c27e89128093003c054401182620042022c6b3159100fe4f9807d017900de1238c6e8037097c00640178da610ac3b5401187f60eb404280b1068634840bf8252801f005c01b8011050a0a740074017806e18ac02880370022087403783ff002e148c14e82fd011a0194689860505be0b6c3d282030145005e01b801100360bf42f68151002d006e01b821d002201bc0248d1305be00fc170814b03d2029400d829d011900fe01b82df002201bc04f823c806f00dc022803f07e6044c5c18181045203a40244037808a00fc76b8011043a012418c83b1006e0b5c1b4894d0be2017c0464037808a00fc10e80490632060430783f3002242743b48e391b86023411f8087065200dc28f85f10c0a068476087150d5e1ba40c78143052a0f2412a81fd1c82032c4f58f7d09dd00de022803f043a012418c81810c1e00da02fc0b902a1011601f8045023640640244045807e)) (q (ReplayFast.packedGroup 6 0xae00f8e53085e00ac0ba896e80570124028822713a9007e3958b148037006c30a804903763b5c0158a770bee07c4729901f154603843bb8753003e27541c8900c805707c4729802a8037012439584bd03e2394c00d87770e3605340078af120ea033c24c414d83e2394c0d6401b88320a940f88e530ea622c44ea81bf0e562bc4433814d03e2394c2028603097a41e473c86b5025a027406d801a837f07c472987531162275430181bb1ff62e2c2b0900c83771cac57841ad8c9a3fbc58841a59582077c58241a1825a3fec1484043808623420cbc21b0e56012458a81a113aa01441bd800f0856109c0cb8aa283431cac58a8e8f15461acc3a987c707d6086c2068199864e10ca0cbc12b15b5063e2338b8708c9060e14c801681130d0c20d8088817317f46ee8e2d1802019c104408b8172022a050c0a10aa505f60e483e7015608d20b9c2310922121c64c414f8c9624ba06fc00f08ea053a04bc5f9096a3132021c2a5015e02ac4e840098092010c606900d00920a4c0be83d101be00240218c0d1d7e025c20f8173001e161c0c740979f8e025c35a404382fa107c1e880490526010c0cb8183009205cc007862303a213fc31b85e71c5a15ec0c74197809205f41008196808705f410080430092065e2c985d52019010e0248183009205f41e880df0086107c0b982930c46074427f86370bce15ec7e3800f031f00a4110822d1399037e06f80490c46147425d821081bf188c06f80490bf6092427f8f60817f02bc05f80ab138d061e0228133031d060e4a28f6082ff34dc0d18c9a82fb188c76680491bbe17ec0e882a881ff088c07f404d8e2a1c5c0268232815f02b405789b282e705cc0bcc5a5009105ce02486410092426c0be85050b26175480a402f8d7600ba0a1c4510dc6161204fc091117900e62eb8fa6804f009c58d817f024e2c8404f8af70072093427c8ae0807305e45128173042a003a013c027098a050a013c1271642027c57b8173001e050c2d18b0901a2289410a807f0072009c570403982e6003c0a1809f15ee16740bf85fb01a2289410a90710d5e2c640938b21083606fc4ed803914fe407c0c08a5282ff027c57b8173001e050c0bf81650f1628940b4816716362b8430b841b0bf62e2c83886730306167432f86f1203e09c436c86dd0b3623a41d441838286027c57b817f02ca05cc007878b144a05a42628b1a82ff01140938b2102e6003c0a18179144a10640bf89db02660fbc1068cbf0eee1d4c4b98b191fde036c58d417f813e2bdc0a18ffb025a049c5908179144a10640b9800f02fe2c6c10a80da82ff42240a1809f15ee3fec5c585fb20e219cc0bc81730c2e3fbc31f865f16c20b3479386f1203e256427e84fb0db231c20bcc143013e034457b41278286027c02c8af6813f05cc0078143024e276c0bf8b1b03062a9c2058187008a1cac5908179144a272c04f877907820fa43d98ff914fe01ac5704187824e276c1f38183154e05fc58d809f144a1cac0ba8b20830706ec09389db028610ac1bd417f837605fc3e68ae082ff049c4ed8173001e08b40a184050e562c8424d8175154e04ac51241278376049c1f58173001e08b40a187cd15c23fbc58c884d0a3628940d68044824f2c6c0b9800f0e562c840938a25085a07440a1861b03ae08b406485fb06ba096c53f80c5008a02ac1958133111e061c0d28b1902ca102c1058aa7060a143466d85531965049e0a18173001e1cac590861b045a272c0b481990ef22c643b1812718462c220b9c173030601141f9817f1f8a2b820bfc17f0286060c0229019164209340678b1a82ff050c0c18045210a06844ed417382fe2c6c0a18183008a42144ed8af7044e1cac590819715c205cc58c8853144a06b6216825a832f050c0c1819682ff2bdc0dd81430b4a060c022908513b62bdc113849502e62c642f985fb07fe33dc0bd8c3709361c5c28f86e9144a2a9c06a8327102605fc53f418382860d3c0d6818300a2089c4ed41ad8286070430b85a5035a19bc4ed41ad95ee07043f08a25041e050c0e0834f035a2b8428d8fef1631070657b81c120ea2b820e0cb1b0396289471f89db027a070458c41cb882634143db880720722c64433820f13b507063ba8142835b060c83a8af6830701140c18b1b028606b48038a2507ce1cac04f8b211d1e2a9a0d6c1831636050c217805113b62b840b9813d1631060e0a1842f00a2276c0c18a25200e2b840b9851b1631060e0d68143085e01444ed83e7081a10cc3e3875303be2c640b9818303771cac59041ad82860cac1938a7f154e1cac590842b088506961f5857282e72bdc57089db1dae011411381430eea28943958413164205cc58d41a187620fcc1078f3f1449066609a8dc4832f109c12d8044831f011409b89e0831b1cac5944187834a16f4141418188360d0c1f985fb20e238dc0438edf066d05fe18b805482f717ec6d7417987fa3f1c074883d051a3e220b1cdef1c320bb468d4161994231ec1768c4a8263088c1f58b7a824f17dc1c3411d8c2a106461081fa81e317e482640d982d20362072c52908ea058a027ce351d8500e620c870903960fc42f981350cb61da43b7876d1c7205843cc87630f4e1fe45b18cbf17462cec2a4811d007203c4552403981560fc40d682b7079a19c401c804f0f0e0d5c12740b58686) (ReplayFast.packedGroup 6 0x26640f740d38006012401181bf063a07040c7850501a506fe18e852b02de070414c84030041023e526872b14b900ee0dd8023011e072c0248051037e028c2828f25008e00ec02641cb8092000c32041bf8092000c2c1403b80762f1a047c04900a206fc01d808f1c1601b417141bf80062122069cfcf0a060c52011c05f004606ec0d680cf802a0122011c0290046012418e81bf1a62033c3814023863a10743e84003800600462d7804880070124001831d012a169401181cb000606ec18e83af037a034c2698e1b106e186c008868d16aa19ec1eb863709fa081a011c0230019072e0dd81ad82e604fc10789a482f7006c6ce404d835a0132081c04709ca3c92026cc610286318a001c17b0005004630d810306c218fc2fc8e8f0e1d000e024816f0b4a16ac18e80110bf6100c0e0829909360f8424c800308460132008c1c10b4a0fec008849b0931072618e887b178e26645fa41bb8376071e74881c18b82021a0ddce91037606fe0df8a63065229120dfc323064a28f20ddc41f063a2f820b7c16f065a0ca4537416f82de29320d6c1490036366a0bdc1ad00be05ea0d6c05f010e3a44051417b865a089c4d240a382f6028c113899a8003130c000414b810201fc0a541a58c52032200ac52d0029049e1fa8fc481933e2406484f5107a049c78f41a1827e295a0ccc049037a405a0cbc0cf0091063e6d381431b3d06060c0813f041e086c4cf4181827e27c4113898e82fb1904024417b8436028a0b9c13f13ed021e0438a4c8037123c00d40818102006a0b8c5210035056e245801a8293122400d4145890e006a0a1c48300350506248801a827f1a7400d4001890e0002044c3ab011102d611380b4814f1794053413b80b60522099c13b021d049e2c6854c821f05ec02440fd84b6012206dc3e7043102d619581e080b3016401640318e2e00c438840a3939a083c50d407f80fe006a04dc47501350236083836080af023402b88f2810f0cb41928a9c8107071c130800e80e3028c259801a80b717ec0244001828a05c43f8800100b5015e08580fd19b9010e041801a807f12c40b9801a805f12b40a1801a803f286400d401d88ae006e038814100360344729401b809203440248b8b00b2210c01f802f024e007c00e80430dce006c6898055010e185c2ce847910ba407437e8f6702b6063c289401b803a275402b81270092210c357801b14ee0fc40559095099216f46bd8792808701240178057003e00744ea81a115be04fc02181a4803701240178057003e00744ea801b034204fc05a80439a2629cc0ef8a648037012402c803f005e049c00e89d5008602d40998ac700362b0205ac057003a275456f813f1542407c5384087803a275458a841900362b0416e8b068087012402c803f005e049c02b801d13aa344c0218b150832021c0998ac4810f00744ea813f01b629d2021c0491a26210c2fd8057003a275430b859d0a6e359c41184d70ad228ec0968087027e28da017c17d024e015c024801f003a275402c8043005e2c3c09a865b15be29e46898b0a808700744ea800f12f2344c31d8954805f106430a804917161ba44218057003a275458681350cb6043c12c82bf15b6010c689802f016a29d2021c049003a010c80f8181149d05f627c813d018e126209ec0590091049e00f894300ae00744ea812714163b5c50f81350cb627ec6898adf1439049e00f894300ae00744ea83ef0d5a04cc2fa81db143a344c05589fa80af012402b80d11441015e02480590eda1fe43b48e39003e00744ea80571dae04f44c08b0f026a17cc2a485c51da2049a09ec0570ed238e400f84f915b62fac4bf405780ae0112093c4f915b5015e02b876d0f4e012400f801d13aa049c1748adb1442095c209897a824f007c4bf80570092016458a82a114421da471c864d1621015e00e89d50eda1e9c00f805715b6095c4bf405780920d3c00f801d018e06840af80291a5a1bf467283f90bf6015a063cfef009100fe02480e1003f01240679075003e012456d80c71fe2007401f89d4818f007c56d8049003a275424c8e530eea00fe588813d1619007e01f8e53003e2b1201fc41f20de2b1200fc4f92032126200ec071018e41d406f8049003a181c00f9023208e190401f85b6803f049c03880491ff604b471f8e530832007c06d800c803f012400f801c824f01c40248189162900fe0388e3f02b2282c00e8e3513f6394c049833f007d031e00e80710092062471f8e530932007e30b90230881007600f801d1ca638fc578401d803a01c600f8af0803b38fc02483f70bfa2884063801d054a2de44d88fff1545007653b801d203e2a8a00ece3f1442012406a82e5018e3f24527832519e63cec03380710039031e71f8a210092062458a8fc9014a17f418e80c714ee0cc455180d50f2e1212063c049054a026a015d04f211619cc1bd84270bf6186c3608c390ace071438f857b0cf5007e0d68aa30092031c028801f005625fc1bd8427085a2b6c0958a20818f275409381ad005610bc68981bb081610e453b869b024e344c53b8753005605f431d80c71dae2c32093c127009206644ea872b162a13ac51041278e562c540cb812683331cac0df83eb00561acc3a987c70376102c0cc41bf824e2c2a0ddcaa3035b3a3c00f41758766317a0a6c33b04c60cf2070c475001d))) (q (q (ReplayFast.packedGroup 6 0x3b3421283bb034100fe01f8c84806b0e6438140238052008c02b810301fa024c08280f50e0601342c786931fa611f437f8073212e1b7c2b680350282023201ac0f700ae03f40818093009a041407a80e5006a003c0788b9c8047070407b80f5016e040c08280df01fa024c59c8057004601dc17781d981e231520e0c0fd0206024c76b83bd18bd06863818c8c833b03d40344145828a318a02bc55d02a6015c094c1070a9e157407a882303821c5433a83d70806343c2f340578aba040c07e809301ea3b5c11281c10e2a0ef4167805681e306840b481728007000c06f4077816201dc05e817f033604a2048c0e501e212d407b80a906ea0244023417f81ee13ec2f3409b810a05aa023c09b012e011c234864b0c8e12e42a0416b801e040c0bc84e0817b02c40838d4909f603942f3800f0206114a05dc4a5183100160ef809d000a026604c81430292325204ec09d1936050470f4005805200142ae855f02fe05246544005800a01fc64d4005858600142bf80bd005205245a88c4118e60ac40ed804b18a607a40ce81d918ae26cc05d85d1030d02ee0258107016213542f3857d030e05ac1ef80ba83b7039423241679272059c4df415d8a6e05720b5c5e30aa209b20b3c16b02ce265a094c12903b5077e65281491c4107360e68e0683b71414280883a83a7319c0a48da6839b050c70141cb94de02ac4e64049809238540a28e0e8093056c0a18e1c8087010c02440f181e201220e3ce8d009107067b98048837f405c024411b82360122015c02b009106ee81e804880b301640244097812e012205cc0b90091034606880488347411c0244039807201220cfc37b0091044e0898048832b193c024419185a601220c2c185009106261ee804883073784024417b861a01220bac49b009104be097804882e330dc024415795fe01220aacffb0091054e5c5804882a33f2c024414da10601220a5c843009104de7ea804880d701ac0244125a01a0122091c8770091048632f8048823f3b74024410d9eae0122085cea50091041e31a8048820b167402441038b56012207ec5a9009103e62d1804881ef186402440f58bee0122074c61b0091036e30e8048818714bc02440b78c7e0122059c63d009102c631b8048815317e402440a18142006c0ad8c9e814332540a08e16813b05140a48c9e813712340244087827e2692034cf610091007e257801e80c740ec024405180a2026c02440518c120fdc38a81cf00923f247fd818900a242243aa80950fa219fc20d86191ec218f429685611b9e00d42ac85b716d604942cd4043880640f438b80550db20f62019c42d01f900be0cf8cb8803301cc01740158682036a004c0490162018c024800908be021c03480191c7e00546bf401980d2021c00480e902aa117c1fe8fc70bfa38fc0e78043003200cc061865d1bee02742be40698012117c07b4009801238fc0e3804900d20ecc6bf80879c7e0532034c049084a212a00cc87b1e6e2ba2004c0431c7e0024748887a8013010c0248033003200242fe8b7903ca01a40078e3f077a010c71f833d010d00660218049006617f430e8e3f04122ba40f681851c5a1ad41998ce700320ecc0ca8a2f0b3a37da019c5fd0c3a02a2004c033009217f430e863d1bba0484050800903d902867e383d10c3a17f40f68ddd03a20974050881c801317f430e863d02ae044c2848505001216da019c033009101a605980690fa620446ee40b38c3a3924766806707a2306a043cc7d034634ca021c0490802061407c8e3f1c6a017c00780870fba02cc05b85fd1c5a0974216861d01ea098c19d83bb18fa010c6fb85a302031c0c6fc40f980be38d4007822d1c7e2932043ce3f04c610c404340f79c7e0eea07ac1b70fa60812070ce0b1a3e064206ec171004d00d627d85790069034e046814102b63182060c13f13e1026664d801b1c2500c63298647187200c2047c14918c902360bd8c64811704d409b8990807700ec0ad81451b35020e2fe8048809f364c0a18d90807f050c643403b9b4a050c6ce40238126013200bc0e102a1005600a8017004314b40244015802a0c740b78183038100560248021002a0eec080810d011e33740db8022804300541dd80170932365408d8020802b012400a8016804300ec007851f0042012402880f9021a0c7467a811f19850086001831d0042037402b403b8076066c086851f063a330c07c810d036e33d201dc10b021a317a00bc017007e013c007807f0076020c00b83ba8107023c62f403b802e0eec01d4071803a318201dc08b002e013c007807f007e317c07a8071042a311c0b781c10076187404c800f00fe317c110822d0852098c09180c10206271c434828d190a020c00e859d1391022e298804f807e005c046814b0116013c0a98174811b00fc00b83bb0a560234047c107021a3222046cd950216317a038c107020230ea01fc017012500ee50d832d13ed008e68c80f51b29008618e802106c203d40868c4880430c7403d808c802f012401180510376028c0698003002e00847e7803e80430c74001803b01a6008c0b78017020a023c0e0829906260f4407b80710d7e0082047c50f007d005e01181c102de034c01d8003063a072c0df8017061e2aca00bc31d02de07040e58299171a266400b828f011d072e14c89a9118506fe14c83150626) (ReplayFast.packedGroup 6 0x33e07b85e6818700840a640b781ee000c0c1408f811e007a054c0f70152030c05b405380a6074a018c05b0061032e113837080eb00ec03a40b1816215e2037c20d00dd023e082808e8193017c18340bd80be2d8205dc0f91c4902ce02d835c815f008423940a3801a278a050c05b1b7d0276001817080cb08b4095404986da043a023cc390d5e03140cd8027015e027406e807f013e011c54089e107e222c401a876f02761d443cc86a30d4e045c08884c9063a0cac0658aab1ffa2bea023c0dd187204140238c3d0b5a03bc0244047820a04a461a8065008d027e2a1801d1376331204ec02700b61abc07c80fd013a27844d989e3013e27a4074813d031227341f4832b042e03244cd409f8e5609644e680d11335027607e80f9015e02745918a8107e222c43b4876f1c721e642648aab1d1e2ca4395864d15f60344513409d8bea03e409a81dd0ed21db471c87630ff206a404e80f30a9214d402c802d165a03445b18a28813b07743b687f90ede1fac2fa84cf0b9604d42a4409b804205f204cc03b1d1e0ce443d805f018a000c66d4029800616da000c703000200a4033803b01b20034110816680030214381803b032602640be87030076064c04c8d5701ba0144084800118ae33b43c280ed1975026601080071ab1006e0b1801b02c101be68583bf00dd025e2ae80d680cf00ec06f401980ce006204acb29160620c44f4408d95120cac581404180822f8a030c061007d01de001812280df120410f403f803e000c2db8129007d007e003806f01be007c0cc81cc80df007c036c19b0125015e0378a1a8093012401fc0030b7100d601381430089005e5048169157500460c380de800f00d4001c05b00d20394083800700b60044001810302f2066c0ea8017012a0744575808d017a1c0c04c4017809a01b403b40138ce61b647e980eb0e09001e0088003002e001c01f805700da05e4058810302fe004c014406d9672006c5d940618a06041c03040578022040c0bc80e509c100fe00b8007000600440268057007d005e0bc8007020e000c008809515d63e2475f8ecd0e0614141e880990162004408182c30e2d001e003806d000600440bc803b00be06045758f890e060272003c06d000600440bc803b0336001c0b5805f03022bac17f8016800f01b40088003020605e407b809b000e025c00980a08137004401d81d1039e0602036c0110136000e0d9800280271624009905880c3236407480b109f6140c38f80fb0315000e00180e30046008401180e501ee060c08180bb037a01b402f8061009d01b60cb8003004603dc40f80ef00da399c28282a3093a060c32386530046040c0dc81bd016200c420181bb11221bc2011c05b00d1000e01d805f01b6000c06781808007000c05480f501b6065c011817d013e140c0678c19031d027e0cb80db0006008c0be81990386008483b8bff00da3032011c0a901ea004405880bb0045000e06d803b0676065c04f80e90166043405b81030146040438f88d902322d5477d80028203040c0cc850302b6013a051c0e9021a025204fc12501b600ec19d819700be040c00880a30232053c77d81ad000700440cd8003013d028e00881b902060664051816d074a09ec4d486530c8e348437881ba8147036c01d819700be028c24c40db80760cec0cc819701b62bac7c48ecd1d7e0f441ed805b021a0724080409580be01860c0803b832e06fc00881210292054403080d303660bbc011c0d317fe00ec077868f004501860a88145029206fc008804f037e01840a48011032e0e9c0144061829205140df801102a2013404a81210d960cdc0938061005105460df810300220544161814a82b7039405d4151837e040c00881490336021405d816b001505260908149028a2d9a0a4c1bf00be00440d64145837e06d4177801100be05140d681bf0022066404dc19b0016026c0694145837e004402f83af036a0bbc0cb8145082e05220a2c1bf036a0bbc0088199075e017c081819710de2d5407286cb08c605120a4c1ad0931048620e81bf0206407c83780850241014e0058053009905160d6804c828717d417b40b98d5e071a01ec0b9007a06ac5b98ebe800300846ab810918ae129424f8d531aaa050c0008cba828700846ab810918ae00440db4109821200a20a0c9b501fa1cca09bc0fd02ad042e1b2815e805f32d40178c3e813f36040a18d82811f144c24b81ab003d02360e880c88017002c0464047998a050c66340378106068a005c1410289001e054804706de1ffc01b800b000e027a032c0ef00ca30e2046c08f1b4901ce2a28fd080cb01b4600810a80af03945ba403f9b520524634403789b626ea01ac0050b6d008e2aa8068802f1c0c0504005820603f40498017004601fc59c805718c20014082804d05fe056c046807703b1008e08180de802f040c06f80fd042a08b400b802300120302011c22d044203c200bc005020603d409b81af08423b1c03287f2800b005c02880230206037c1108215000a03f409f898e800b040c08280df01fa01fc04981d100e6001407a8150800b03f4081810501be01fc02b809300ee001401a803e802f008c07e8017044208b401b80f1827e267a01bc023002e08b410a80091435005e08180fd0126005c00780f50e563b5c689894912c60ef43b88953010200da039c0db05de)) (q (ReplayFast.packedGroup 6 0x21400b8027015a1acc3a987c70012285c003806b0131002600b83eb044e001c20484331d1e20e2003c01700ae0016033800180120344004800702aa066c7638011037e0034009800101f201fc0698b390282006c048800a8003001400480190001004e0108012802306fc0088009002a001400c800101f2008c6898024803304f400440158012001c0aa819b1d8d0046004800702aa066c76380110045004e00b81728023005c004800702aa00340428021019a01fc61a4005800a00240688017144e002400381550022266c00b8013000e00341108d2b189e01fc03e80f913de223c4fa4013802e002400381550115004627c8008800f001c0cd801102be001607a8005024900460288008800f002402880490022001c054819b00120fcc79f8011000e04bc5ae8f43002606c4044813d0001004e0088007025e00241f98f3f027a054c01880011fa601d2003c0070025004600b800907e6004400a836d1e7e05ca00ac1530011004e03f800d19160db46514011825e00340cd801106220642008c00d0022012c0c840118336057405d400d80da016c06c40098012003400a814700260044078819b0012003400a8019003e01fc008822d016626cc195801d18b9007e0208b43011e399c1d38b368033031c00440158052004c03f800d0012066c01e8159080a06141db8391191500360068013825e0022006c0170182005c11680090022266c02b8ed7209e10140cf817b02ea011435784070cc220e450383e7002a10cc1a0812d0f8a1f1c0f487af0f2a02947fc84c9001a01745004009802e00b4015805b209e422c33986e90012015c009813301da0c5c031857b01d5004e00b802b005a002402b808503ea0ffc0ba817b0066422c374904f0ce603b433d801305921a4c00f8021003100b60158011002e27340738033133500ae00b8011005600b44cd4015802e08b4202801100ae067c0bd81750cc2101c41c8014805b073c042805b005a422c827909f19ca417c02a80e301ae2d1427e8068805b005c02b802b80b600ac06480bd1d7e03a427f80388057074402d81a50053004407389cc803b3a4419c4011803a0884008802915f600ac3b0875309e2344c013402b8052088400e8afb026a2e8c52640298022016c00e82210056011401785f3026220c444782f702ca1db4016807f0ec61fe407c8029008500be00b8a2701660632015c017002200743958d13021e071c01386e90bea1acc02a876d0ec61fe40148a2700662ca2014c221026204d42a4821f02ca00ec299802d01f211dc2c94011802e016c00e822103ae066c0088a1b15f6072c53781d10be604d40ee83f1154a1db45bd807b00fe1fe40b285490a6614d4067802d01f20aec2c9811b08ee03140538cdf005e0f441ea810a802300740eb83eb0e5600445948095011a2a2407f876f015602d41e48799008a02e415c4011803a08840eb819b1d1e0ce43d4802902be004469240298442075c0e38085008e048a00ec12f033a01fc11080e50069005e02d80290006007400b81f101be3b1c015813d13d200dc051816904b204744f0812f00fd00de00e8017032a021a015c0290006037c02d801d002e2734034872b004227a47478061136e1f3403286608053026c00e8017010d007600e839100c5007601f805f01be0854042801d00c6413c3578383080a06ec02f802900560c5c01b804d0d7201e40399078803b021402f80df00a2009c06e807f209e1abc73c9079014a04b40d487610fce133400e818d15f500fe0418112807701fc0d44017802e00fc042804f0076003c0eb820f0296011c0df404f81ba083c0278053081a083c747802710f61e2406580d514c5014e0eb80c5017e014c74783391981014e747887a809f013c0b7820f03ae02fc06e802714de22c43b78751022e0204526404f841e1034027872b004e1e24544404f8e56023201fc0210045005e0428016803701fc06e8c64802f008c02c80170076003c03f814b0d7a054c107801b012e277c633401b80b2005c80f820f004a00fc003813f0036291201fc03b012500960a586af004a054c01f80b101dd009601d800f00fe024c012403f8076024c0294017816e013c20180590046016c10781d703e2003c03f80270bea02b40dd812516ea0bdc01f8c3500e22bec76b8105002e038462a403f80b6049420181bb014218445ac809f15f604142a8817f007d016602d804f004205340ab800301fa03e40078059203e01bc5918b2d001e04d41078027155e2b7c7cc811480df083c037816900ee1de43b181a700de295203bc64d16622ab202ccafb00de00b2027c0af018602bc05086bd0d72100c0dd817500d6062402d80db085e083c079805900ee017418b85c9024604e403c8599076e013a079cb3113d62a5a06dc7770ea61acc01340af881a083c05780270e563b5c35980450ea61f1c1228a5c815f02bc001805b004e1cac050811f02ae02b43598b290d5e147c3b7801d1ab902be02d820f001e02bc1f5872b00d22ca4010807f154902be02d800f041e04dc03f80359dae00d200dc021003e207c28185050035006602a8279015e006406d404d81f2000c072800f00fe0094058804c81df11e402d8501008503b613c8b44808703dc02140eb81ee0712074c0f7055d038e07b817681b703dc7aa40d981ee043206bc0f70db5) (ReplayFast.packedGroup 1 0x1800100b60272000c0850002003a001c001002e001400489410006048c00340098002005c004894700be266a004c00101be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28297 : (runProg 6 (evenMask 217) (s28297,get4 s28297 0) p28297).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h52 h56 h60 h64 h80 h84 h103 h120 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u52 Z2628 52)
  have u59 := (R u64 (R u60 (R u52 Z3057 52) 60) 64)
  have u58 := (R u64 (R u60 (R u52 Z3063 52) 60) 64)
  have u44 := (R u64 (R u60 (R u52 Z3069 52) 60) 64)
  have u28 := (R u64 (R u60 (R u52 Z3070 52) 60) 64)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28297 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z767,(R (R Z5218 u56 56) u120 120),Z767,Z767⟩,⟨(R u93 Z1534 93),(R Z6486 u59 59),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z7688 u28 28),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R u8 Z160 8),(R (R Z4174 u56 56) u120 120),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z990,(R (R Z5490 u56 56) u120 120),Z990,Z990⟩,⟨Z1819,Z6821,Z1819,Z1819⟩,(R u52 (R u49 Z2576 49) 52)⟩,⟨⟨(R u8 Z367 8),Z4567,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1180,Z5746,Z1180,Z1180⟩,⟨(R u103 Z2008 103),(R Z7084 u28 28),(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R Z3047 u124 124)⟩,⟨⟨Z547,Z5020,Z547,Z547⟩,⟨(R Z1381 u28 28),Z6130,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2222,(R Z7424 u80 80),Z2222,Z2222⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3767,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u8 Z788 8),(R (R Z5273 u56 56) u120 120),(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u93 Z1583 93),Z6586,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2420 109),(R (R Z7780 u44 44) u59 59),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u65 Z233 65),Z4231,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1083 93),Z5542,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1855,(R Z6865 u44 44),Z1855,Z1855⟩,(R u49 Z2682 49)⟩,⟨⟨(R u65 Z434 65),Z4691,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1203,(R (R Z5813 u56 56) u120 120),Z1203,Z1203⟩,⟨(R u8 Z2043 8),(R Z7188 u80 80),(R u8 Z2043 8),(R u8 Z2043 8)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z570,(R Z5079 u84 84),Z570,Z570⟩,⟨Z1408,Z6242,Z1408,Z1408⟩,⟨Z2272,(R Z7448 u80 80),Z2272,Z2272⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5330 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z6729 u59 59),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,(R (R Z2486 u80 80) u128 128)⟩,⟨⟨(R Z295 u72 72),(R (R (R Z4300 u56 56) u84 84) u120 120),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1125,Z5608,Z1125,Z1125⟩,⟨Z1936,(R Z6934 u80 80),Z1936,Z1936⟩,(R Z2783 u120 120)⟩,⟨⟨Z488,Z4926,Z488,Z488⟩,⟨(R u29 Z1255 29),(R Z5986 u28 28),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2133,(R Z7299 u80 80),Z2133,Z2133⟩,Z3337⟩,⟨⟨(R Z613 u80 80),Z5133,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1469 29),(R (R Z6322 u44 44) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2299 45),Z7493,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4119,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z934,Z5426,Z934,Z934⟩,⟨Z1756,(R Z6783 u80 80),Z1756,Z1756⟩,(R u113 Z2519 113)⟩,⟨⟨(R u103 Z345 103),(R (R Z4498 u56 56) u120 120),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1146,(R (R Z5676 u56 56) u120 120),Z1146,Z1146⟩,⟨Z1961,Z7001,Z1961,Z1961⟩,(R u113 Z2934 113)⟩,⟨⟨Z509,(R (R Z4975 u56 56) u120 120),Z509,Z509⟩,⟨Z1343,(R Z6058 u28 28),Z1343,Z1343⟩,⟨Z2178,(R (R Z7400 u28 28) u80 80),Z2178,Z2178⟩,Z3433⟩,⟨⟨Z695,(R (R Z5174 u56 56) u120 120),Z695,Z695⟩,⟨(R u93 Z1494 93),Z6386,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2322 109),(R Z7544 u59 59),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3724,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z774 u80 80),Z5236,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1554 29),Z6534,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R (R Z7716 u28 28) u44 44) u59 59),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z182,(R Z4190 u84 84),Z182,Z182⟩,⟨(R u52 Z996 52),(R (R Z5505 u56 56) u120 120),(R u52 Z996 52),(R u52 Z996 52)⟩,⟨(R u52 Z1828 52),(R Z6831 u28 28),(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u49 Z2588 49)⟩,⟨⟨(R u8 Z371 8),Z4587,(R u8 Z371 8),(R u8 Z371 8)⟩,⟨Z1190,(R (R Z5757 u56 56) u120 120),Z1190,Z1190⟩,⟨(R u103 Z2013 103),(R Z7088 u44 44),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z555,(R (R Z5047 u56 56) u120 120),Z555,Z555⟩,⟨(R (R Z1385 u28 28) u59 59),Z6150,(R (R Z1385 u28 28) u59 59),(R (R Z1385 u28 28) u59 59)⟩,⟨Z2229,(R Z7429 u80 80),Z2229,Z2229⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3799,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u8 Z792 8),(R (R Z5299 u56 56) u120 120),(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u93 Z1593 93),(R Z6634 u44 44),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2424 109),(R Z7844 u59 59),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z256,(R (R Z4239 u56 56) u120 120),Z256,Z256⟩,⟨Z1107,Z5567,Z1107,Z1107⟩,⟨(R Z1865 u116 116),(R (R Z6881 u58 58) u59 59),(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R u113 Z2719 113)⟩,⟨⟨(R u65 Z447 65),Z4707,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u8 Z1213 8),(R (R Z5849 u56 56) u120 120),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u103 Z2057 103),(R Z7192 u80 80),(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z5091,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1412,(R Z6298 u80 80),Z1412,Z1412⟩,⟨Z2279,(R (R Z7458 u58 58) u80 80),Z2279,Z2279⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z900,(R (R (R Z5359 u56 56) u84 84) u120 120),Z900,Z900⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6740,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2507 113)⟩,⟨⟨(R Z299 u72 72),Z4336,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1133,(R (R Z5621 u56 56) u120 120),Z1133,Z1133⟩,⟨Z1945,(R Z6938 u80 80),Z1945,Z1945⟩,Z2828⟩,⟨⟨Z496,(R Z4941 u84 84),Z496,Z496⟩,⟨(R u93 Z1292 93),(R Z6002 u44 44),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2159 u44 44) u58 58),Z7312,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,Z3357⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5141,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1474 29),(R (R Z6338 u58 58) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2304 45),(R Z7505 u44 44),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4126 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z958,(R (R Z5450 u56 56) u120 120),Z958,Z958⟩,⟨Z1762,(R (R Z6790 u58 58) u80 80),Z1762,Z1762⟩,(R u52 (R u49 Z2525 49) 52)⟩,⟨⟨(R u8 Z355 8),Z4520,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1155,(R (R Z5698 u56 56) u120 120),Z1155,Z1155⟩,⟨Z1967,Z7056,Z1967,Z1967⟩,(R u126 Z2979 126)⟩,⟨⟨Z519,Z4991,Z519,Z519⟩,⟨Z1347,(R Z6074 u44 44),Z1347,Z1347⟩,⟨Z2184,(R (R Z7404 u44 44) u80 80),Z2184,Z2184⟩,Z3451⟩,⟨⟨(R Z719 u80 80),(R (R Z5189 u56 56) u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1502 29),Z6414,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2329,(R Z7571 u44 44),Z2329,Z2329⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3738,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z780,Z5246,Z780,Z780⟩,⟨(R u29 Z1565 29),(R Z6541 u44 44),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2394 45),(R Z7738 u58 58),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R Z191 u84 84),Z4202,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u52 Z1005 52),(R (R Z5517 u56 56) u120 120),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u52 Z1837 52),Z6840,(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u113 Z2614 113)⟩,⟨⟨(R u8 Z375 8),(R (R Z4607 u56 56) u120 120),(R u8 Z375 8),(R u8 Z375 8)⟩,⟨Z1195,(R (R Z5775 u56 56) u120 120),Z1195,Z1195⟩,⟨(R u103 Z2023 103),Z7108,(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩,⟨⟨Z560,Z5060,Z560,Z560⟩,⟨Z1391,Z6194,Z1391,Z1391⟩,⟨Z2236,(R (R Z7434 u28 28) u80 80),Z2236,Z2236⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3818,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z796,(R (R Z5309 u56 56) u120 120),Z796,Z796⟩,⟨(R u64 Z1626 64),(R Z6682 u59 59),(R u64 Z1626 64),(R u64 Z1626 64)⟩,(R u64 Z2455 64)⟩,⟨⟨Z267,(R Z4256 u84 84),Z267,Z267⟩,⟨Z1114,(R (R Z5577 u56 56) u120 120),Z1114,Z1114⟩,⟨(R Z1869 u116 116),Z6893,(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R (R Z2755 u56 56) u62 62)⟩,⟨⟨Z465,Z4904,Z465,Z465⟩,⟨Z1229,Z5954,Z1229,Z1229⟩,⟨(R (R Z2082 u72 72) u120 120),Z7207,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,Z3318⟩,⟨⟨Z599,Z5097,Z599,Z599⟩,⟨Z1451,(R Z6309 u80 80),Z1451,Z1451⟩,⟨(R Z2289 u124 124),(R Z7464 u80 80),(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3574⟩⟩,⟨⟨⟨Z88,Z4062,Z88,Z88⟩,⟨Z908,(R Z5385 u84 84),Z908,Z908⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6761 u58 58),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2511 113)⟩,⟨⟨(R u8 Z305 8),(R (R Z4356 u56 56) u120 120),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1137,(R (R Z5643 u56 56) u120 120),Z1137,Z1137⟩,⟨Z1949,Z6951,Z1949,Z1949⟩,(R u103 Z2832 103)⟩,⟨⟨Z500,(R (R (R Z4948 u56 56) u84 84) u120 120),Z500,Z500⟩,⟨Z1315,(R Z6022 u59 59),Z1315,Z1315⟩,⟨Z2165,(R Z7341 u59 59),Z2165,Z2165⟩,Z3395⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5148,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1484 93),Z6350,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2312 45),(R (R Z7515 u28 28) u44 44),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4147,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z979,Z5464,Z979,Z979⟩,⟨(R u103 Z1796 103),Z6798,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u49 Z2532 49)⟩,⟨⟨(R u8 Z359 8),Z4535,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1170,(R (R Z5713 u56 56) u120 120),Z1170,Z1170⟩,⟨Z1972,(R Z7069 u80 80),Z1972,Z1972⟩,(R Z2996 u124 124)⟩,⟨⟨Z534,Z5003,Z534,Z534⟩,⟨Z1354,(R Z6094 u59 59),Z1354,Z1354⟩,⟨(R (R Z2210 u44 44) u59 59),(R Z7411 u80 80),(R (R Z2210 u44 44) u59 59),(R (R Z2210 u44 44) u59 59)⟩,Z3456⟩,⟨⟨Z724,(R Z5197 u84 84),Z724,Z724⟩,⟨(R u29 Z1508 29),(R Z6450 u28 28),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2334 45),Z7597,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3760,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z784,Z5263,Z784,Z784⟩,⟨(R u29 Z1569 29),Z6554,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7750 u44 44),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u65 Z221 65),Z4211,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1070 93),Z5533,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1848,(R Z6849 u44 44),Z1848,Z1848⟩,(R u60 (R u52 Z2637 52) 60)⟩,⟨⟨Z406,Z4655,Z406,Z406⟩,⟨Z1199,(R (R Z5798 u56 56) u120 120),Z1199,Z1199⟩,⟨(R u103 Z2027 103),(R Z7120 u28 28),(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨Z564,Z5068,Z564,Z564⟩,⟨Z1396,Z6214,Z1396,Z1396⟩,⟨Z2240,(R (R (R Z7442 u28 28) u59 59) u80 80),Z2240,Z2240⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3824,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5318 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1653 u80 80),Z6719,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R Z2482 u128 128)⟩,⟨⟨Z291,(R Z4275 u84 84),Z291,Z291⟩,⟨Z1119,(R (R Z5594 u56 56) u120 120),Z1119,Z1119⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6925 u44 44),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u126 Z2769 126)⟩,⟨⟨Z478,Z4915,Z478,Z478⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z5970 u80 80),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u109 Z2115 109),(R Z7285 u59 59),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3325⟩,⟨⟨Z606,Z5117,Z606,Z606⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z6314 u80 80),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R Z2293 u124 124),(R (R Z7484 u59 59) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4088,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z930 u84 84),(R (R (R Z5408 u56 56) u84 84) u120 120),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1733,(R Z6779 u80 80),Z1733,Z1733⟩,(R u113 Z2515 113)⟩,⟨⟨(R u103 Z341 103),(R (R Z4408 u56 56) u120 120),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1142,(R (R Z5659 u56 56) u120 120),Z1142,Z1142⟩,⟨Z1954,Z6974,Z1954,Z1954⟩,(R u113 Z2921 113)⟩,⟨⟨Z504,Z4961,Z504,Z504⟩,⟨(R (R Z1333 u28 28) u58 58),(R Z6042 u80 80),(R (R Z1333 u28 28) u58 58),(R (R Z1333 u28 28) u58 58)⟩,⟨Z2174,(R (R Z7381 u44 44) u59 59),Z2174,Z2174⟩,Z3417⟩,⟨⟨Z682,Z5160,Z682,Z682⟩,⟨(R u93 Z1489 93),Z6366,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2317 109),(R Z7532 u44 44),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4163,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z984 u84 84),Z5472,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u103 Z1808 103),Z6810,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u113 Z2556 113)⟩,⟨⟨(R u8 Z363 8),(R (R Z4540 u56 56) u120 120),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1175,Z5733,Z1175,Z1175⟩,⟨Z1976,(R (R Z7075 u44 44) u80 80),Z1976,Z1976⟩,Z3043⟩,⟨⟨Z543,Z5014,Z543,Z543⟩,⟨Z1358,Z6114,Z1358,Z1358⟩,⟨Z2217,(R (R Z7416 u44 44) u80 80),Z2217,Z2217⟩,Z3463⟩,⟨⟨Z746,Z5208,Z746,Z746⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z6466 u44 44),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 Z2357 109),(R (R Z7641 u28 28) u59 59),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3718,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z771 u80 80),Z5222,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z6502 u28 28),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u109 Z2362 109),(R (R Z7690 u28 28) u44 44),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z161,(R (R Z4175 u56 56) u120 120),Z161,Z161⟩,⟨Z992,(R (R Z5495 u56 56) u120 120),Z992,Z992⟩,⟨(R u52 Z1821 52),(R Z6822 u44 44),(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u52 (R u49 Z2578 49) 52)⟩,⟨⟨(R u8 Z368 8),(R (R Z4574 u56 56) u120 120),(R u8 Z368 8),(R u8 Z368 8)⟩,⟨Z1181,(R (R Z5749 u56 56) u120 120),Z1181,Z1181⟩,⟨(R u103 Z2009 103),Z7085,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R Z3048 u124 124)⟩,⟨⟨Z548,(R (R Z5025 u56 56) u120 120),Z548,Z548⟩,⟨(R (R Z1382 u28 28) u59 59),Z6134,(R (R Z1382 u28 28) u59 59),(R (R Z1382 u28 28) u59 59)⟩,⟨Z2223,(R Z7425 u80 80),Z2223,Z2223⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3773,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z789,Z5279,Z789,Z789⟩,⟨(R u93 Z1590 93),Z6610,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2421 109),(R Z7789 u59 59),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z244,Z4234,Z244,Z244⟩,⟨Z1091,(R (R Z5547 u56 56) u120 120),Z1091,Z1091⟩,⟨Z1857,(R (R Z6866 u44 44) u58 58),Z1857,Z1857⟩,(R u113 Z2708 113)⟩,⟨⟨(R u65 Z440 65),(R (R Z4694 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u8 Z1204 8),(R (R Z5839 u56 56) u120 120),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u8 Z2045 8),(R Z7189 u80 80),(R u8 Z2045 8),(R u8 Z2045 8)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z576,(R Z5083 u84 84),Z576,Z576⟩,⟨Z1409,Z6246,Z1409,Z1409⟩,⟨Z2273,(R (R Z7451 u59 59) u80 80),Z2273,Z2273⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5335 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z6733 u80 80),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,(R (R Z2487 u80 80) u128 128)⟩,⟨⟨(R Z296 u72 72),Z4314,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1128,Z5610,Z1128,Z1128⟩,⟨Z1937,(R (R Z6935 u28 28) u80 80),Z1937,Z1937⟩,Z2787⟩,⟨⟨Z489,Z4927,Z489,Z489⟩,⟨(R u93 Z1281 93),Z5990,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2136,(R (R Z7300 u44 44) u80 80),Z2136,Z2136⟩,Z3339⟩,⟨⟨(R Z614 u80 80),(R (R Z5134 u56 56) u120 120),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1470 29),(R (R Z6323 u44 44) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2300 45),(R Z7494 u44 44),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4122,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z936,(R (R Z5427 u56 56) u120 120),Z936,Z936⟩,⟨Z1759,(R Z6784 u80 80),Z1759,Z1759⟩,(R u113 Z2521 113)⟩,⟨⟨(R u103 Z346 103),(R (R Z4499 u56 56) u120 120),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1147,Z5688,Z1147,Z1147⟩,⟨Z1962,(R (R Z7019 u44 44) u58 58),Z1962,Z1962⟩,(R u113 Z2939 113)⟩,⟨⟨Z511,Z4980,Z511,Z511⟩,⟨Z1344,Z6062,Z1344,Z1344⟩,⟨Z2179,(R Z7401 u80 80),Z2179,Z2179⟩,Z3434⟩,⟨⟨Z696,(R (R Z5179 u56 56) u120 120),Z696,Z696⟩,⟨(R u93 Z1496 93),Z6402,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2324 109),(R (R Z7550 u44 44) u59 59),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z776,Z5237,Z776,Z776⟩,⟨(R u29 Z1555 29),Z6537,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2383 45),(R (R Z7725 u28 28) u59 59),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R Z4192 u84 84),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u52 Z999 52),Z5509,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u52 Z1830 52),(R (R Z6832 u28 28) u44 44),(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R u49 Z2591 49)⟩,⟨⟨(R u8 Z372 8),Z4595,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1191,Z5760,Z1191,Z1191⟩,⟨(R u103 Z2015 103),Z7090,(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z556,Z5050,Z556,Z556⟩,⟨Z1388,Z6154,Z1388,Z1388⟩,⟨Z2230,(R Z7430 u80 80),Z2230,Z2230⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3800,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z793,Z5302,Z793,Z793⟩,⟨(R u93 Z1594 93),(R (R Z6642 u44 44) u58 58),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2435,(R (R Z7846 u58 58) u59 59),Z2435,Z2435⟩⟩,⟨⟨(R u8 Z261 8),(R (R Z4240 u56 56) u120 120),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1108,(R (R Z5568 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1866,(R Z6886 u80 80),Z1866,Z1866⟩,(R u113 Z2720 113)⟩,⟨⟨Z455,(R (R Z4718 u56 56) u120 120),Z455,Z455⟩,⟨(R u8 Z1215 8),(R (R Z5853 u56 56) u120 120),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u103 Z2058 103),(R (R Z7195 u44 44) u80 80),(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u64 (R u60 Z3271 60) 64)⟩,⟨⟨Z593,Z5092,Z593,Z593⟩,⟨Z1440,(R Z6302 u80 80),Z1440,Z1440⟩,⟨Z2281,(R (R Z7459 u59 59) u80 80),Z2281,Z2281⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4050,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z901,(R Z5368 u84 84),Z901,Z901⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6741 u44 44),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2508 113)⟩,⟨⟨Z300,Z4351,Z300,Z300⟩,⟨Z1134,Z5633,Z1134,Z1134⟩,⟨Z1946,(R Z6941 u80 80),Z1946,Z1946⟩,(R u103 Z2829 103)⟩,⟨⟨Z497,(R Z4943 u84 84),Z497,Z497⟩,⟨(R u93 Z1293 93),Z6010,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z7313 u44 44),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3359⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5143,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1476 29),(R (R Z6341 u59 59) u80 80),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2306 45),(R Z7510 u59 59),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4128 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z959,Z5455,Z959,Z959⟩,⟨Z1763,(R (R Z6791 u59 59) u80 80),Z1763,Z1763⟩,(R u52 (R u49 Z2526 49) 52)⟩,⟨⟨(R u8 Z356 8),Z4527,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1158,Z5701,Z1158,Z1158⟩,⟨Z1968,(R Z7057 u28 28),Z1968,Z1968⟩,(R u126 Z2989 126)⟩,⟨⟨Z522,Z4997,Z522,Z522⟩,⟨Z1348,Z6082,Z1348,Z1348⟩,⟨Z2185,(R Z7406 u80 80),Z2185,Z2185⟩,Z3452⟩,⟨⟨(R Z720 u80 80),(R Z5193 u84 84),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1503 29),Z6418,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2330 45),(R Z7576 u59 59),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z781,Z5249,Z781,Z781⟩,⟨(R u29 Z1566 29),(R Z6542 u44 44),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2395 45),(R Z7739 u59 59),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z4206,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R u52 Z1008 52),Z5520,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R Z1840 u44 44),(R Z6841 u44 44),(R Z1840 u44 44),(R Z1840 u44 44)⟩,(R u113 Z2615 113)⟩,⟨⟨(R u8 Z377 8),(R (R Z4608 u56 56) u120 120),(R u8 Z377 8),(R u8 Z377 8)⟩,⟨Z1196,(R (R Z5779 u56 56) u120 120),Z1196,Z1196⟩,⟨(R u103 Z2024 103),Z7110,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩,⟨⟨Z561,Z5062,Z561,Z561⟩,⟨Z1393,Z6195,Z1393,Z1393⟩,⟨Z2237,(R (R Z7435 u28 28) u80 80),Z2237,Z2237⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3820,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u8 Z797 8),(R Z5313 u84 84),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R Z1627 u28 28),Z6713,(R Z1627 u28 28),(R Z1627 u28 28)⟩,(R Z2457 u44 44)⟩,⟨⟨Z281,(R Z4258 u84 84),Z281,Z281⟩,⟨Z1116,Z5580,Z1116,Z1116⟩,⟨(R Z1870 u116 116),Z6905,(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R (R Z2756 u56 56) u62 62)⟩,⟨⟨Z471,Z4906,Z471,Z471⟩,⟨(R (R Z1248 u72 72) u84 84),Z5958,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2083,(R Z7227 u28 28),Z2083,Z2083⟩,Z3319⟩,⟨⟨Z600,(R (R Z5098 u56 56) u120 120),Z600,Z600⟩,⟨(R Z1460 u84 84),(R Z6310 u80 80),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2290,(R (R Z7466 u59 59) u80 80),Z2290,Z2290⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4066,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z926,(R (R (R Z5386 u56 56) u84 84) u120 120),Z926,Z926⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6762 u59 59),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2512 113)⟩,⟨⟨(R u8 Z306 8),Z4370,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1138,Z5646,Z1138,Z1138⟩,⟨Z1950,(R Z6957 u59 59),Z1950,Z1950⟩,(R u103 Z2833 103)⟩,⟨⟨Z501,Z4955,Z501,Z501⟩,⟨(R Z1328 u28 28),Z6030,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2166,(R Z7360 u59 59),Z2166,Z2166⟩,Z3397⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5150,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1485 93),Z6354,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2313 109),(R (R Z7520 u28 28) u59 59),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4148,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z980,Z5466,Z980,Z980⟩,⟨(R u103 Z1797 103),(R Z6804 u59 59),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u113 Z2553 113)⟩,⟨⟨(R u8 Z360 8),Z4536,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1171,Z5718,Z1171,Z1171⟩,⟨Z1973,(R Z7070 u80 80),Z1973,Z1973⟩,Z3037⟩,⟨⟨Z536,Z5007,Z536,Z536⟩,⟨Z1355,Z6102,Z1355,Z1355⟩,⟨(R Z2211 u44 44),(R (R Z7412 u28 28) u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3458⟩,⟨⟨Z729,(R Z5198 u84 84),Z729,Z729⟩,⟨(R u93 Z1527 93),Z6454,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2336 45),(R Z7625 u59 59),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3761,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u8 Z785 8),(R (R Z5264 u56 56) u120 120),(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u93 Z1580 93),Z6570,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2411 109),(R Z7761 u59 59),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u65 Z226 65),Z4212,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1076 93),Z5537,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1849,(R Z6854 u59 59),Z1849,Z1849⟩,(R u60 (R u52 Z2642 52) 60)⟩,⟨⟨(R u1 Z408 1),(R (R Z4659 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1200,(R (R Z5803 u56 56) u120 120),Z1200,Z1200⟩,⟨(R u103 Z2028 103),(R Z7130 u44 44),(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z3211⟩,⟨⟨Z565,(R (R Z5069 u56 56) u120 120),Z565,Z565⟩,⟨Z1402,Z6218,Z1402,Z1402⟩,⟨Z2241,(R Z7444 u80 80),Z2241,Z2241⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5322 u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1654 u128 128),(R Z6720 u28 28),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R Z2483 u80 80)⟩,⟨⟨Z292,(R Z4276 u84 84),Z292,Z292⟩,⟨Z1121,Z5602,Z1121,Z1121⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6930 u59 59),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u126 Z2777 126)⟩,⟨⟨Z480,Z4916,Z480,Z480⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),Z5974,(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨(R u109 Z2116 109),(R Z7293 u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3328⟩,⟨⟨Z607,Z5122,Z607,Z607⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z6315 u80 80),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R Z2294 u124 124),(R (R (R Z7486 u58 58) u59 59) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4095,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z931 u84 84),(R Z5411 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1735,(R Z6780 u80 80),Z1735,Z1735⟩,(R u113 Z2516 113)⟩,⟨⟨(R u103 Z342 103),(R (R Z4455 u56 56) u120 120),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1143,(R (R Z5668 u56 56) u120 120),Z1143,Z1143⟩,⟨Z1956,(R Z6975 u44 44),Z1956,Z1956⟩,(R u113 Z2927 113)⟩,⟨⟨Z506,(R (R Z4962 u56 56) u120 120),Z506,Z506⟩,⟨Z1335,Z6046,Z1335,Z1335⟩,⟨Z2175,(R Z7390 u59 59),Z2175,Z2175⟩,Z3424⟩,⟨⟨Z692,(R (R Z5161 u56 56) u120 120),Z692,Z692⟩,⟨(R u93 Z1490 93),Z6370,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2318 109),(R Z7539 u44 44),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3645⟩⟩,⟨⟨⟨Z141,Z4170,Z141,Z141⟩,⟨(R Z985 u84 84),Z5475,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u103 Z1809 103),(R Z6811 u44 44),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u113 Z2557 113)⟩,⟨⟨(R u8 Z364 8),Z4551,(R u8 Z364 8),(R u8 Z364 8)⟩,⟨Z1177,(R (R Z5734 u56 56) u120 120),Z1177,Z1177⟩,⟨(R u103 Z2004 103),(R (R Z7080 u59 59) u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z3044⟩,⟨⟨Z544,Z5015,Z544,Z544⟩,⟨Z1359,Z6118,Z1359,Z1359⟩,⟨Z2218,(R Z7419 u80 80),Z2218,Z2218⟩,Z3464⟩,⟨⟨Z747,Z5212,Z747,Z747⟩,⟨(R u93 Z1531 93),Z6474,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z7660 u44 44),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z772 u80 80),Z5230,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z6506 u28 28) u44 44),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z7695 u28 28) u59 59),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z165,(R (R Z4176 u56 56) u120 120),Z165,Z165⟩,⟨(R u52 Z993 52),(R (R Z5499 u56 56) u120 120),(R u52 Z993 52),(R u52 Z993 52)⟩,⟨Z1822,(R Z6829 u28 28),Z1822,Z1822⟩,(R u52 (R u49 Z2579 49) 52)⟩,⟨⟨(R u8 Z369 8),(R (R Z4575 u56 56) u120 120),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1184,Z5754,Z1184,Z1184⟩,⟨(R u103 Z2010 103),Z7086,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R Z3049 u124 124)⟩,⟨⟨Z550,(R (R Z5038 u56 56) u120 120),Z550,Z550⟩,⟨(R (R Z1383 u28 28) u59 59),Z6138,(R (R Z1383 u28 28) u59 59),(R (R Z1383 u28 28) u59 59)⟩,⟨Z2224,(R Z7426 u80 80),Z2224,Z2224⟩,Z3491⟩⟩,⟨⟨⟨Z35,Z3793,Z35,Z35⟩,⟨Z790,(R (R Z5281 u56 56) u120 120),Z790,Z790⟩,⟨(R u93 Z1591 93),Z6614,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z7810 u59 59),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z247,Z4235,Z247,Z247⟩,⟨Z1095,Z5554,Z1095,Z1095⟩,⟨Z1859,(R (R Z6867 u44 44) u59 59),Z1859,Z1859⟩,(R u113 Z2713 113)⟩,⟨⟨(R u65 Z441 65),(R (R Z4695 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u8 Z1207 8),(R (R Z5843 u56 56) u120 120),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u8 Z2048 8),(R Z7190 u80 80),(R u8 Z2048 8),(R u8 Z2048 8)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R (R Z5084 u56 56) u84 84) u120 120),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1410,(R Z6286 u59 59),Z1410,Z1410⟩,⟨Z2275,(R Z7453 u80 80),Z2275,Z2275⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z883,(R (R (R Z5336 u56 56) u84 84) u120 120),Z883,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6736,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2505 49)⟩,⟨⟨(R Z297 u72 72),Z4316,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1131,(R (R Z5613 u56 56) u120 120),Z1131,Z1131⟩,⟨Z1940,(R Z6936 u80 80),Z1940,Z1940⟩,(R (R Z2810 u39 39) u56 56)⟩,⟨⟨Z491,Z4932,Z491,Z491⟩,⟨(R u93 Z1286 93),Z5994,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2157 u44 44) u58 58),(R (R Z7305 u59 59) u80 80),(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,Z3341⟩,⟨⟨(R Z616 u80 80),Z5138,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1472 29),(R Z6330 u80 80),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2302 45),(R Z7501 u28 28),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4123,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z941,Z5433,Z941,Z941⟩,⟨Z1760,(R Z6785 u80 80),Z1760,Z1760⟩,Z2522⟩,⟨⟨(R Z347 u72 72),Z4511,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1148,(R (R Z5689 u56 56) u120 120),Z1148,Z1148⟩,⟨Z1963,(R Z7029 u59 59),Z1963,Z1963⟩,(R Z2942 u125 125)⟩,⟨⟨Z512,Z4981,Z512,Z512⟩,⟨Z1345,Z6066,Z1345,Z1345⟩,⟨Z2182,(R Z7402 u80 80),Z2182,Z2182⟩,Z3436⟩,⟨⟨Z714,(R (R Z5183 u56 56) u120 120),Z714,Z714⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z6406 u28 28),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2326 109),(R Z7559 u59 59),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z778,Z5242,Z778,Z778⟩,⟨(R u29 Z1556 29),Z6538,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2385 45),Z7733,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R Z189 u72 72),Z4194,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1001,Z5510,Z1001,Z1001⟩,⟨Z1831,(R (R Z6837 u28 28) u59 59),Z1831,Z1831⟩,(R u113 Z2612 113)⟩,⟨⟨(R u8 Z373 8),Z4603,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1193,(R (R Z5770 u56 56) u120 120),Z1193,Z1193⟩,⟨(R u103 Z2019 103),(R Z7093 u59 59),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z557,(R (R Z5053 u56 56) u120 120),Z557,Z557⟩,⟨Z1389,Z6178,Z1389,Z1389⟩,⟨Z2231,(R (R Z7431 u58 58) u80 80),Z2231,Z2231⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3810,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u8 Z794 8),(R (R Z5303 u56 56) u120 120),(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u93 Z1595 93),Z6674,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u64 Z2443 64)⟩,⟨⟨(R u8 Z262 8),Z4251,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1111,Z5571,Z1111,Z1111⟩,⟨(R Z1867 u116 116),Z6887,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R Z2731 u125 125)⟩,⟨⟨Z459,(R (R Z4719 u56 56) u120 120),Z459,Z459⟩,⟨(R u8 Z1218 8),(R (R Z5859 u56 56) u120 120),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u103 Z2061 103),(R (R Z7199 u58 58) u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u64 Z3274 64)⟩,⟨⟨Z594,Z5093,Z594,Z594⟩,⟨Z1442,(R Z6303 u80 80),Z1442,Z1442⟩,⟨Z2283,(R (R Z7461 u44 44) u80 80),Z2283,Z2283⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4058 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z906,(R (R (R Z5369 u56 56) u84 84) u120 120),Z906,Z906⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6746 u59 59),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2509 113)⟩,⟨⟨(R u8 Z302 8),(R (R Z4354 u56 56) u120 120),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1135,(R (R Z5634 u56 56) u120 120),Z1135,Z1135⟩,⟨Z1947,(R (R Z6943 u58 58) u80 80),Z1947,Z1947⟩,(R u103 Z2830 103)⟩,⟨⟨Z498,(R Z4946 u84 84),Z498,Z498⟩,⟨Z1304,Z6014,Z1304,Z1304⟩,⟨(R (R Z2162 u44 44) u58 58),(R Z7318 u59 59),(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,Z3392⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5144 u56 56) u120 120),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1477 29),(R (R Z6342 u59 59) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2307 45),(R Z7513 u28 28),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4143,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z960,Z5459,Z960,Z960⟩,⟨(R Z1788 u39 39),Z6794,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u49 Z2528 49)⟩,⟨⟨(R u8 Z357 8),Z4531,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1167,(R (R Z5704 u56 56) u120 120),Z1167,Z1167⟩,⟨Z1969,(R Z7066 u59 59),Z1969,Z1969⟩,(R u126 Z2990 126)⟩,⟨⟨Z531,(R (R Z4998 u56 56) u120 120),Z531,Z531⟩,⟨Z1349,Z6086,Z1349,Z1349⟩,⟨Z2187,(R (R Z7408 u58 58) u80 80),Z2187,Z2187⟩,Z3454⟩,⟨⟨(R Z721 u80 80),(R Z5194 u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1505 29),(R Z6422 u44 44),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2331 45),(R Z7580 u28 28),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3758,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u8 Z782 8),Z5253,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u29 Z1567 29),(R Z6543 u44 44),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2398 45),(R Z7741 u44 44),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z4207,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1042,Z5527,Z1042,Z1042⟩,⟨Z1845,(R Z6846 u59 59),Z1845,Z1845⟩,(R u113 Z2616 113)⟩,⟨⟨(R u8 Z378 8),Z4619,(R u8 Z378 8),(R u8 Z378 8)⟩,⟨Z1197,(R (R Z5785 u56 56) u120 120),Z1197,Z1197⟩,⟨(R u103 Z2025 103),(R Z7111 u44 44),(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩,⟨⟨Z562,Z5064,Z562,Z562⟩,⟨Z1394,Z6198,Z1394,Z1394⟩,⟨Z2238,(R (R Z7436 u28 28) u80 80),Z2238,Z2238⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3821,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5316 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1637,(R Z6716 u80 80),Z1637,Z1637⟩,Z2466⟩,⟨⟨Z282,(R Z4272 u84 84),Z282,Z282⟩,⟨Z1117,(R (R Z5583 u56 56) u120 120),Z1117,Z1117⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6910 u44 44),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R Z2757 u56 56)⟩,⟨⟨Z472,Z4910,Z472,Z472⟩,⟨(R (R Z1249 u84 84) u120 120),Z5962,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u45 Z2084 45),(R (R Z7241 u28 28) u44 44),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3320⟩,⟨⟨Z601,Z5110,Z601,Z601⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z6311 u80 80),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R Z2291 u124 124),(R (R (R Z7472 u44 44) u59 59) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4078,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z927,(R (R (R Z5399 u56 56) u84 84) u120 120),Z927,Z927⟩,⟨Z1712,(R Z6764 u80 80),Z1712,Z1712⟩,(R u113 Z2513 113)⟩,⟨⟨(R u8 Z308 8),Z4379,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1139,(R (R Z5649 u56 56) u120 120),Z1139,Z1139⟩,⟨Z1951,(R Z6969 u59 59),Z1951,Z1951⟩,(R Z2835 u120 120)⟩,⟨⟨Z502,Z4956,Z502,Z502⟩,⟨(R (R Z1329 u28 28) u58 58),Z6034,(R (R Z1329 u28 28) u58 58),(R (R Z1329 u28 28) u58 58)⟩,⟨Z2170,(R Z7368 u59 59),Z2170,Z2170⟩,Z3401⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5153 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1486 93),(R Z6358 u28 28),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2314 109),Z7523,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4155,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z981,Z5467,Z981,Z981⟩,⟨(R u103 Z1798 103),Z6806,(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u113 Z2554 113)⟩,⟨⟨(R u8 Z361 8),(R (R Z4538 u56 56) u120 120),(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1172,Z5720,Z1172,Z1172⟩,⟨Z1974,(R (R Z7071 u28 28) u80 80),Z1974,Z1974⟩,Z3038⟩,⟨⟨Z539,(R (R Z5008 u56 56) u120 120),Z539,Z539⟩,⟨Z1356,Z6106,Z1356,Z1356⟩,⟨(R (R Z2212 u44 44) u59 59),(R Z7414 u80 80),(R (R Z2212 u44 44) u59 59),(R (R Z2212 u44 44) u59 59)⟩,Z3460⟩,⟨⟨Z731,(R Z5202 u84 84),Z731,Z731⟩,⟨(R u93 Z1528 93),Z6458,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2338 45),(R Z7635 u28 28),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3762,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u8 Z786 8),Z5268,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u93 Z1581 93),(R Z6574 u44 44),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2412 109),(R Z7769 u44 44),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z227 65),Z4219,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1077 93),(R (R Z5538 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1851,(R Z6856 u44 44),Z1851,Z1851⟩,(R u60 (R u52 Z2648 52) 60)⟩,⟨⟨(R u1 Z421 1),Z4671,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1201,(R (R Z5807 u56 56) u120 120),Z1201,Z1201⟩,⟨(R u103 Z2029 103),(R Z7150 u59 59),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R Z3237 u59 59)⟩,⟨⟨Z566,(R Z5073 u84 84),Z566,Z566⟩,⟨Z1406,(R Z6234 u80 80),Z1406,Z1406⟩,⟨Z2269,(R Z7445 u80 80),Z2269,Z2269⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5323 u56 56) u84 84) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6723,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R (R Z2484 u80 80) u128 128)⟩,⟨⟨Z293,(R Z4296 u84 84),Z293,Z293⟩,⟨Z1122,Z5603,Z1122,Z1122⟩,⟨Z1924,(R Z6932 u80 80),Z1924,Z1924⟩,(R u126 Z2778 126)⟩,⟨⟨Z483,(R (R Z4917 u56 56) u120 120),Z483,Z483⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z5978,(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨(R u109 Z2121 109),(R (R Z7296 u28 28) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3333⟩,⟨⟨Z611,(R (R Z5123 u56 56) u120 120),Z611,Z611⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z6318 u80 80),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2297 45),Z7489,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4106 u56 56) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z932 u84 84),(R (R (R Z5414 u56 56) u84 84) u120 120),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1736,(R Z6781 u80 80),Z1736,Z1736⟩,(R u113 Z2517 113)⟩,⟨⟨Z343,Z4467,Z343,Z343⟩,⟨Z1144,Z5674,Z1144,Z1144⟩,⟨Z1957,(R Z6984 u28 28),Z1957,Z1957⟩,(R u113 Z2928 113)⟩,⟨⟨Z507,Z4968,Z507,Z507⟩,⟨Z1336,Z6050,Z1336,Z1336⟩,⟨Z2176,(R Z7398 u80 80),Z2176,Z2176⟩,Z3427⟩,⟨⟨Z693,Z5164,Z693,Z693⟩,⟨(R u93 Z1491 93),(R Z6374 u44 44),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2319 109),Z7541,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3647⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4171,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R Z986 u84 84),Z5476,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1815,(R Z6818 u28 28),Z1815,Z1815⟩,(R u113 Z2558 113)⟩,⟨⟨(R u8 Z365 8),Z4555,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1178,(R (R Z5739 u56 56) u120 120),Z1178,Z1178⟩,⟨(R u103 Z2006 103),Z7082,(R u103 Z2006 103),(R u103 Z2006 103)⟩,Z3045⟩,⟨⟨Z545,Z5016,Z545,Z545⟩,⟨Z1360,Z6122,Z1360,Z1360⟩,⟨Z2219,(R (R Z7421 u59 59) u80 80),Z2219,Z2219⟩,Z3465⟩,⟨⟨Z748,Z5213,Z748,Z748⟩,⟨(R u93 Z1532 93),Z6478,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2359 109),(R (R Z7671 u44 44) u59 59),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z773 u80 80),(R (R Z5231 u56 56) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1553,(R Z6514 u28 28),Z1553,Z1553⟩,⟨(R u109 Z2364 109),(R (R Z7698 u28 28) u44 44),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z176,Z4187,Z176,Z176⟩,⟨Z995,Z5502,Z995,Z995⟩,⟨(R u52 Z1824 52),(R Z6830 u28 28),(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u49 Z2587 49)⟩,⟨⟨(R u8 Z370 8),(R (R Z4576 u56 56) u120 120),(R u8 Z370 8),(R u8 Z370 8)⟩,⟨Z1186,Z5755,Z1186,Z1186⟩,⟨(R u103 Z2011 103),Z7087,(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R Z3050 u124 124)⟩,⟨⟨Z551,(R (R Z5043 u56 56) u120 120),Z551,Z551⟩,⟨(R (R Z1384 u28 28) u59 59),(R Z6142 u44 44),(R (R Z1384 u28 28) u59 59),(R (R Z1384 u28 28) u59 59)⟩,⟨Z2225,(R (R Z7427 u44 44) u80 80),Z2225,Z2225⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3794,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u8 Z791 8),(R (R Z5294 u56 56) u120 120),(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u93 Z1592 93),(R Z6622 u59 59),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7825 u44 44) u59 59),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u8 Z249 8),(R (R Z4238 u56 56) u120 120),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1102,(R (R Z5555 u56 56) u120 120),Z1102,Z1102⟩,⟨Z1862,(R Z6876 u59 59),Z1862,Z1862⟩,(R u113 Z2714 113)⟩,⟨⟨(R u65 Z446 65),(R (R Z4696 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u8 Z1209 8),Z5846,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R (R Z2051 u39 39) u56 56),(R (R Z7191 u28 28) u80 80),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,(R Z3263 u125 125)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z5088,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1411,(R Z6294 u80 80),Z1411,Z1411⟩,⟨Z2277,(R (R Z7454 u44 44) u80 80),Z2277,Z2277⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z894,(R (R (R Z5348 u56 56) u84 84) u120 120),Z894,Z894⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6737 u28 28),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2506 113)⟩,⟨⟨Z298,Z4334,Z298,Z298⟩,⟨Z1132,Z5616,Z1132,Z1132⟩,⟨Z1943,(R Z6937 u80 80),Z1943,Z1943⟩,(R u103 Z2827 103)⟩,⟨⟨Z492,(R (R Z4933 u56 56) u120 120),Z492,Z492⟩,⟨(R u93 Z1287 93),Z5998,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2158 u44 44),(R Z7309 u28 28),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3351⟩,⟨⟨(R Z617 u80 80),Z5139,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1473 29),(R Z6334 u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2303 45),Z7504,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4124,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z954,(R (R Z5439 u56 56) u120 120),Z954,Z954⟩,⟨Z1761,(R (R Z6786 u44 44) u80 80),Z1761,Z1761⟩,(R u52 (R u49 Z2523 49) 52)⟩,⟨⟨(R u8 Z354 8),Z4519,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1154,(R (R Z5694 u56 56) u120 120),Z1154,Z1154⟩,⟨Z1966,(R Z7053 u80 80),Z1966,Z1966⟩,(R u126 Z2978 126)⟩,⟨⟨Z518,(R (R Z4987 u56 56) u120 120),Z518,Z518⟩,⟨Z1346,Z6070,Z1346,Z1346⟩,⟨Z2183,(R Z7403 u80 80),Z2183,Z2183⟩,Z3439⟩,⟨⟨(R Z718 u80 80),Z5186,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1501 29),Z6410,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z7567 u28 28),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u8 Z779 8),(R (R Z5243 u56 56) u120 120),(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u29 Z1564 29),Z6539,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2386 45),(R Z7734 u44 44),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4198,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u52 Z1002 52),Z5514,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u52 Z1834 52),Z6839,(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u113 Z2613 113)⟩,⟨⟨(R u8 Z374 8),(R (R Z4606 u56 56) u120 120),(R u8 Z374 8),(R u8 Z374 8)⟩,⟨Z1194,Z5773,Z1194,Z1194⟩,⟨(R u103 Z2022 103),(R Z7107 u28 28),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u126 Z3202 126)⟩,⟨⟨Z559,(R Z5057 u84 84),Z559,Z559⟩,⟨Z1390,Z6186,Z1390,Z1390⟩,⟨Z2235,(R (R Z7432 u59 59) u80 80),Z2235,Z2235⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3813,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u8 Z795 8),Z5306,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1606,(R Z6678 u58 58),Z1606,Z1606⟩,(R u64 Z2445 64)⟩,⟨⟨(R u8 Z263 8),(R Z4254 u84 84),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1113,(R (R Z5573 u56 56) u120 120),Z1113,Z1113⟩,⟨(R Z1868 u116 116),Z6889,(R Z1868 u116 116),(R Z1868 u116 116)⟩,Z2734⟩,⟨⟨Z460,(R (R Z4720 u56 56) u120 120),Z460,Z460⟩,⟨(R Z1223 u56 56),(R (R Z5865 u56 56) u120 120),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2067,(R (R Z7200 u59 59) u80 80),Z2067,Z2067⟩,(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨Z595,Z5096,Z595,Z595⟩,⟨Z1445,(R (R Z6306 u28 28) u80 80),Z1445,Z1445⟩,⟨Z2286,(R Z7463 u80 80),Z2286,Z2286⟩,Z3572⟩⟩,⟨⟨⟨Z87,(R Z4060 u84 84),Z87,Z87⟩,⟨Z907,(R (R (R Z5378 u56 56) u84 84) u120 120),Z907,Z907⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6749 u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2510 113)⟩,⟨⟨(R u8 Z303 8),(R (R Z4355 u56 56) u120 120),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1136,(R (R Z5639 u56 56) u120 120),Z1136,Z1136⟩,⟨Z1948,(R (R Z6944 u59 59) u80 80),Z1948,Z1948⟩,Z2831⟩,⟨⟨Z499,(R Z4947 u84 84),Z499,Z499⟩,⟨Z1307,(R Z6018 u58 58),Z1307,Z1307⟩,⟨Z2164,(R Z7330 u59 59),Z2164,Z2164⟩,Z3393⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5147,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1483 29),(R (R Z6343 u59 59) u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2308 45),(R Z7514 u28 28),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4146,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z962,(R (R Z5460 u56 56) u120 120),Z962,Z962⟩,⟨Z1789,(R Z6795 u28 28),Z1789,Z1789⟩,(R u49 Z2529 49)⟩,⟨⟨(R u8 Z358 8),Z4534,(R u8 Z358 8),(R u8 Z358 8)⟩,⟨Z1169,Z5711,Z1169,Z1169⟩,⟨Z1971,(R Z7068 u80 80),Z1971,Z1971⟩,(R u126 Z2991 126)⟩,⟨⟨Z533,Z5002,Z533,Z533⟩,⟨Z1353,(R Z6090 u58 58),Z1353,Z1353⟩,⟨Z2189,(R (R Z7409 u59 59) u80 80),Z2189,Z2189⟩,Z3455⟩,⟨⟨Z722,(R Z5195 u84 84),Z722,Z722⟩,⟨(R u29 Z1506 29),Z6430,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2333 45),(R Z7590 u44 44),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3759,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z783,(R (R Z5254 u56 56) u120 120),Z783,Z783⟩,⟨(R u29 Z1568 29),Z6550,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2409 109),(R Z7746 u59 59),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u1 Z195 1),Z4210,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1044 29),(R (R Z5528 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1846,Z6848,Z1846,Z1846⟩,(R u113 Z2617 113)⟩,⟨⟨(R u8 Z379 8),Z4651,(R u8 Z379 8),(R u8 Z379 8)⟩,⟨Z1198,Z5797,Z1198,Z1198⟩,⟨(R u103 Z2026 103),(R Z7116 u59 59),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩,⟨⟨Z563,Z5067,Z563,Z563⟩,⟨Z1395,Z6202,Z1395,Z1395⟩,⟨Z2239,(R (R (R Z7437 u28 28) u44 44) u80 80),Z2239,Z2239⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5317 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1643,Z6718,Z1643,Z1643⟩,Z2472⟩,⟨⟨Z290,(R Z4274 u84 84),Z290,Z290⟩,⟨Z1118,Z5593,Z1118,Z1118⟩,⟨(R u109 Z1905 109),(R Z6917 u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u126 Z2768 126)⟩,⟨⟨Z475,Z4911,Z475,Z475⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z5966,(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R u109 Z2110 109),(R Z7263 u59 59),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3323⟩,⟨⟨Z605,(R (R Z5111 u56 56) u120 120),Z605,Z605⟩,⟨(R Z1462 u124 124),(R Z6313 u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R Z2292 u124 124),(R (R Z7481 u59 59) u80 80),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4087,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z928,(R (R (R Z5404 u56 56) u84 84) u120 120),Z928,Z928⟩,⟨Z1723,(R Z6777 u59 59),Z1723,Z1723⟩,(R u113 Z2514 113)⟩,⟨⟨Z340,(R (R Z4406 u56 56) u120 120),Z340,Z340⟩,⟨Z1140,Z5658,Z1140,Z1140⟩,⟨Z1953,(R Z6971 u28 28),Z1953,Z1953⟩,Z2893⟩,⟨⟨Z503,Z4957,Z503,Z503⟩,⟨(R (R Z1330 u28 28) u58 58),Z6035,(R (R Z1330 u28 28) u58 58),(R (R Z1330 u28 28) u58 58)⟩,⟨Z2173,(R Z7375 u59 59),Z2173,Z2173⟩,Z3413⟩,⟨⟨Z671,Z5159,Z671,Z671⟩,⟨(R u93 Z1487 93),Z6362,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2315 109),Z7531,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4156,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z983 u84 84),(R (R Z5469 u56 56) u120 120),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1799,(R Z6807 u28 28),Z1799,Z1799⟩,(R u113 Z2555 113)⟩,⟨⟨(R u8 Z362 8),(R (R Z4539 u56 56) u120 120),(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1173,(R (R Z5721 u56 56) u120 120),Z1173,Z1173⟩,⟨Z1975,(R Z7074 u80 80),Z1975,Z1975⟩,Z3042⟩,⟨⟨Z542,Z5011,Z542,Z542⟩,⟨Z1357,(R Z6110 u80 80),Z1357,Z1357⟩,⟨(R (R Z2213 u44 44) u59 59),(R Z7415 u80 80),(R (R Z2213 u44 44) u59 59),(R (R Z2213 u44 44) u59 59)⟩,Z3462⟩,⟨⟨Z745,(R (R (R Z5204 u56 56) u84 84) u120 120),Z745,Z745⟩,⟨(R u93 Z1529 93),Z6462,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2356 109),(R (R Z7636 u28 28) u44 44),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z787,Z5270,Z787,Z787⟩,⟨(R u93 Z1582 93),Z6582,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7774 u59 59),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u65 Z232 65),Z4220,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1082 93),Z5541,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1853,(R Z6861 u59 59),Z1853,Z1853⟩,(R (R u52 Z2651 52) u56 56)⟩,⟨⟨Z429,(R (R Z4679 u56 56) u120 120),Z429,Z429⟩,⟨Z1202,Z5810,Z1202,Z1202⟩,⟨Z2030,(R Z7165 u59 59),Z2030,Z2030⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z567,(R Z5077 u84 84),Z567,Z567⟩,⟨Z1407,Z6238,Z1407,Z1407⟩,⟨Z2270,(R (R Z7446 u44 44) u80 80),Z2270,Z2270⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5329 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z6724 u44 44),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,(R (R Z2485 u80 80) u128 128)⟩,⟨⟨(R Z294 u72 72),(R (R (R Z4298 u56 56) u84 84) u120 120),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1124,(R (R Z5604 u56 56) u120 120),Z1124,Z1124⟩,⟨Z1931,(R Z6933 u80 80),Z1931,Z1931⟩,(R u126 Z2780 126)⟩,⟨⟨Z486,Z4920,Z486,Z486⟩,⟨Z1254,Z5982,Z1254,Z1254⟩,⟨(R u109 Z2122 109),(R Z7298 u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3335⟩,⟨⟨(R Z612 u80 80),Z5132,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1468 29),(R (R Z6321 u44 44) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2298 45),(R Z7490 u28 28),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4107 u56 56) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z933 u84 84),Z5420,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1737,(R (R Z6782 u28 28) u80 80),Z1737,Z1737⟩,(R u113 Z2518 113)⟩,⟨⟨(R u103 Z344 103),Z4471,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1145,Z5675,Z1145,Z1145⟩,⟨Z1960,(R (R Z6985 u28 28) u44 44),Z1960,Z1960⟩,(R u113 Z2933 113)⟩,⟨⟨Z508,Z4974,Z508,Z508⟩,⟨Z1337,Z6054,Z1337,Z1337⟩,⟨Z2177,(R Z7399 u80 80),Z2177,Z2177⟩,Z3432⟩,⟨⟨Z694,Z5173,Z694,Z694⟩,⟨(R u93 Z1493 93),Z6382,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2321 109),(R Z7543 u58 58),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3649⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4172,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z988,(R (R Z5477 u56 56) u120 120),Z988,Z988⟩,⟨Z1818,Z6819,Z1818,Z1818⟩,Z2575⟩,⟨⟨(R u8 Z366 8),Z4563,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1179,(R (R Z5743 u56 56) u120 120),Z1179,Z1179⟩,⟨(R u103 Z2007 103),Z7083,(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R Z3046 u124 124)⟩,⟨⟨Z546,(R (R Z5017 u56 56) u120 120),Z546,Z546⟩,⟨Z1374,(R Z6126 u28 28),Z1374,Z1374⟩,⟨Z2220,(R (R Z7423 u28 28) u80 80),Z2220,Z2220⟩,Z3467⟩,⟨⟨Z750,Z5217,Z750,Z750⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z6482 u58 58),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u109 Z2360 109),(R Z7680 u59 59),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3715⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28297 ok28297)
